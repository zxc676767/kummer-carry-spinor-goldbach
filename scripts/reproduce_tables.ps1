# reproduce_tables.ps1
# Standalone Referee Reproducibility Script for Paper 1:
# "Universal Kummer--Carry Spinor Duality, Unconditional Major-Arc Annihilation,
#  and Fractal Spectral Transfer for Binary Additive Prime Problems"
#
# Reproduces from scratch (zero external dependencies):
#   - Table 1: Universal Kummer-carry spinor duality & major-arc decay (Theorems 1.2 & 1.3);
#   - Table 2: Carry-run decomposition verification & global L^infty supremum decay (Theorem 1.4);
#   - Theorem 1.5: Exact closed-form Riesz-product dyadic-triadic coset identity;
#   - Theorem 1.6: 11-block Rudin-Shapiro Heisenberg bound, exact L^4 kurtosis 4/3 - (-1)^L/(3*2^L),
#                  and exact bond-dimension-4 borrow-memory subtraction MPO verification.

$ErrorActionPreference = "Stop"

$code = @"
using System;
using System.Numerics;

public class Paper1Repro {
    static int PopCount(int x) { int c = 0; while (x > 0) { c += (x & 1); x >>= 1; } return c; }
    static int Count11(int x) { int c = 0; while (x > 0) { if ((x & 3) == 3) c++; x >>= 1; } return c; }
    static int Gcd(int a, int b) { while (b != 0) { int t = b; b = a % b; a = t; } return a; }

    static void FFT(Complex[] buf) {
        int n = buf.Length, j = 0;
        for (int i = 1; i < n; i++) {
            int bit = n >> 1;
            for (; (j & bit) != 0; bit >>= 1) j ^= bit;
            j ^= bit;
            if (i < j) { Complex tmp = buf[i]; buf[i] = buf[j]; buf[j] = tmp; }
        }
        for (int len = 2; len <= n; len <<= 1) {
            double ang = 2.0 * Math.PI / len;
            Complex wlen = new Complex(Math.Cos(ang), Math.Sin(ang));
            for (int i = 0; i < n; i += len) {
                Complex w = Complex.One; int half = len >> 1;
                for (int k = 0; k < half; k++) {
                    Complex u = buf[i + k], v = buf[i + k + half] * w;
                    buf[i + k] = u + v; buf[i + k + half] = u - v; w *= wlen;
                }
            }
        }
    }

    // Exact bond-dimension-4 borrow-memory MPO evaluation of f_RS(2N - m)
    // State index s = 2 * beta + y_prev in {0, 1, 2, 3}
    static double EvalBorrowMpoRS(int twoN, int m, int L) {
        double[] vec = new double[4];
        vec[0] = 1.0; // (beta_0 = 0, y_{-1} = 0)
        for (int j = 0; j < L; j++) {
            int tj = (twoN >> j) & 1;
            int bj = (m >> j) & 1;
            double[] nxt = new double[4];
            for (int beta = 0; beta <= 1; beta++) {
                for (int yPrev = 0; yPrev <= 1; yPrev++) {
                    double cur = vec[2 * beta + yPrev];
                    if (cur == 0.0) continue;
                    int nextBeta = (bj + beta > tj) ? 1 : 0;
                    int yj = ((tj - bj - beta) & 1);
                    double sign = (j >= 1 && yPrev == 1 && yj == 1) ? -1.0 : 1.0;
                    nxt[2 * nextBeta + yj] += cur * sign;
                }
            }
            vec = nxt;
        }
        // Since 1 <= m < 2N < 2^L, final borrow beta_L == 0 identically (sum over y_{L-1} in {0,1})
        return vec[0] + vec[1];
    }

    public static void Run() {
        int maxM = 70000;
        double[] lam = new double[maxM + 1];
        bool[] comp = new bool[maxM + 1];
        for (int p = 2; p <= maxM; p++) {
            if (!comp[p]) {
                for (int m = p * 2; m <= maxM; m += p) comp[m] = true;
                double lp = Math.Log(p);
                for (long pk = p; pk <= maxM; pk *= p) lam[pk] = lp;
            }
        }

        Console.WriteLine("=== Table 1: Universal Kummer-Carry Spinor Duality & Major-Arc Decay ===");
        foreach (int X0 in new int[] { 6000, 12346, 30000, 50000 }) {
            int L = 17, Mfft = 1 << 17, Q0 = 12;
            double sqX = Math.Sqrt(X0);
            bool[] isMaj = new bool[Mfft];
            for (int q = 1; q <= Q0; q++) {
                double bw = 1.0 / (q * sqX);
                for (int a = 0; a <= q; a++) {
                    if (a > 0 && a < q && Gcd(a, q) != 1) continue;
                    if ((a == 0 || a == q) && q > 1) continue;
                    int kLo = Math.Max(0, (int)Math.Ceiling((a / (double)q - bw) * Mfft));
                    int kHi = Math.Min(Mfft - 1, (int)Math.Floor((a / (double)q + bw) * Mfft));
                    for (int k = kLo; k <= kHi; k++) isMaj[k] = true;
                }
            }
            double exactR = 0;
            for (int m = 2; m < X0; m++) if (lam[m] > 0 && lam[X0 - m] > 0) exactR += lam[m] * lam[X0 - m];

            Complex[] bStd = new Complex[Mfft], bTM = new Complex[Mfft], bCarry = new Complex[Mfft];
            for (int m = 2; m < X0; m++) {
                if (lam[m] == 0) continue;
                int carries = 0;
                for (int j = 1; j <= L; j++) { int mask = (1 << j) - 1; if ((m & mask) > (X0 & mask)) carries++; }
                bStd[m] = new Complex(lam[m], 0);
                bTM[m] = new Complex(lam[m] * ((PopCount(m) % 2 == 0) ? 1.0 : -1.0), 0);
                bCarry[m] = new Complex(lam[m] * (((PopCount(m) + carries) % 2 == 0) ? 1.0 : -1.0), 0);
            }
            FFT(bStd); FFT(bTM); FFT(bCarry);
            double sgn2N = (PopCount(X0) % 2 == 0) ? 1.0 : -1.0;
            double majStd = 0, majKS = 0, minKS = 0, da = 1.0 / Mfft;
            for (int k = 0; k < Mfft; k++) {
                double ang = -2.0 * Math.PI * ((long)X0 * k % Mfft) / Mfft;
                Complex ph = new Complex(Math.Cos(ang), Math.Sin(ang));
                double vs = da * (bStd[k] * bStd[k] * ph).Real;
                double vks = sgn2N * da * (bCarry[k] * bTM[k] * ph).Real;
                if (isMaj[k]) { majStd += vs; majKS += vks; } else minKS += vks;
            }
            Console.WriteLine(string.Format(
                "2N={0,5} (s2={1}): R/2N={2:F4}, R_KS/2N={3:F4}, Err={4:E1} | StdMaj={5:F4}, SpinorMaj={6:+0.0000;-0.0000}, SpinorMin={7:+0.0000;-0.0000}",
                X0, PopCount(X0), exactR / X0, (majKS + minKS) / X0, Math.Abs(exactR - (majKS + minKS)) / X0, majStd / X0, majKS / X0, minKS / X0));
        }

        Console.WriteLine("\n=== Table 2: Carry-Run Identity & Global L^infty Supremum Decay ===");
        foreach (int X0 in new int[] { 4160, 8320, 16640, 33280, 6000, 12346, 25000, 50000 }) {
            int L = 17, Mfft = 1 << 17;
            int mismatches = 0;
            double psi = 0.0;
            double sgn2N = (PopCount(X0) % 2 == 0) ? 1.0 : -1.0;
            Complex[] bTM = new Complex[Mfft], bCarry = new Complex[Mfft];
            for (int m = 1; m < X0; m++) {
                int carries = 0;
                for (int j = 1; j <= L; j++) { int mask = (1 << j) - 1; if ((m & mask) > (X0 & mask)) carries++; }
                double epsCarry = ((PopCount(m) + carries) % 2 == 0) ? 1.0 : -1.0;
                double epsDirect = sgn2N * ((PopCount(X0 - m) % 2 == 0) ? 1.0 : -1.0);
                if (Math.Abs(epsCarry - epsDirect) > 1e-9) mismatches++;
                if (lam[m] == 0) continue;
                psi += lam[m];
                bTM[m] = new Complex(lam[m] * ((PopCount(m) % 2 == 0) ? 1.0 : -1.0), 0);
                bCarry[m] = new Complex(lam[m] * epsCarry, 0);
            }
            FFT(bTM); FFT(bCarry);
            double supTM = 0.0, supCarry = 0.0;
            for (int k = 0; k < Mfft; k++) {
                if (bTM[k].Magnitude > supTM) supTM = bTM[k].Magnitude;
                if (bCarry[k].Magnitude > supCarry) supCarry = bCarry[k].Magnitude;
            }
            Console.WriteLine(string.Format("2N={0,5} (s2={1}): Mismatches={2} | sup|S_TM|/psi={3:F4} | sup|S_carry|/psi={4:F4}",
                X0, PopCount(X0), mismatches, supTM / psi, supCarry / psi));
        }

        Console.WriteLine("\n=== Theorem 1.5: Exact Riesz-Product Coset Identity Check (L = 10) ===");
        int Lr = 10;
        for (int k = 0; k <= 5; k++) {
            int denom = 3 * (1 << k);
            double sumSq = 0;
            for (int a = 0; a < denom; a++) {
                if (Gcd(a, denom) != 1) continue;
                double alpha = (double)a / denom;
                double prod = 1.0;
                for (int j = 0; j < Lr; j++) {
                    double s = Math.Sin(Math.PI * (1 << j) * alpha);
                    prod *= 4.0 * s * s;
                }
                sumSq += prod;
            }
            double exactFormula = (k == 0) ? (2.0 * Math.Pow(3, Lr)) : (0.5 * Math.Pow(3, Lr) * Math.Pow(4.0 / 3.0, k));
            Console.WriteLine(string.Format("k={0}: DirectSum={1,12:F2} == ClosedForm={2,12:F2} (AbsErr={3:E2})",
                k, sumSq, exactFormula, Math.Abs(sumSq - exactFormula)));
        }

        Console.WriteLine("\n=== Theorem 1.6: 11-Block Rudin-Shapiro Heisenberg Bound, L^4 Moment 4/3, & Rank-4 Borrow MPO ===");
        foreach (int L in new int[] { 4, 6, 8, 10 }) {
            int Nlen = 1 << L;
            int Mgrid = 1 << (L + 3);
            Complex[] pBuf = new Complex[Mgrid];
            for (int n = 0; n < Nlen; n++)
                pBuf[n] = new Complex(((Count11(n) & 1) == 0) ? 1.0 : -1.0, 0.0);
            FFT(pBuf);
            double supP = 0.0, l4 = 0.0;
            for (int k = 0; k < Mgrid; k++) {
                double mag = pBuf[k].Magnitude;
                if (mag > supP) supP = mag;
                l4 += Math.Pow(mag, 4) / Mgrid;
            }
            double normL4 = l4 / ((double)Nlen * Nlen);
            double exactL4 = (4.0 / 3.0) - (((L & 1) == 0 ? 1.0 : -1.0) / (3.0 * Nlen));
            double heisCeil = Math.Sqrt(2.0) * Math.Sqrt(Nlen);
            Console.WriteLine(string.Format("L={0,2} (2^L={1,4}): sup|P_L|={2,7:F4} <= sqrt(2)*2^(L/2)={3,7:F4} | NormL4={4:F8} == Exact={5:F8} (Err={6:E2})",
                L, Nlen, supP, heisCeil, normL4, exactL4, Math.Abs(normL4 - exactL4)));
        }

        foreach (int X0 in new int[] { 6000, 12346, 30000 }) {
            int L = 16, Mfft = 1 << 16;
            int mpoErr = 0;
            double exactR = 0.0;
            Complex[] bRS = new Complex[Mfft], bBorrow = new Complex[Mfft];
            for (int m = 1; m < X0; m++) {
                double fDirect = ((Count11(X0 - m) & 1) == 0) ? 1.0 : -1.0;
                double fMpo = EvalBorrowMpoRS(X0, m, L);
                if (Math.Abs(fDirect - fMpo) > 1e-9) mpoErr++;
                if (lam[m] > 0 && lam[X0 - m] > 0) exactR += lam[m] * lam[X0 - m];
                if (lam[m] > 0) {
                    bRS[m] = new Complex(lam[m] * (((Count11(m) & 1) == 0) ? 1.0 : -1.0), 0.0);
                    bBorrow[m] = new Complex(lam[m] * fMpo, 0.0);
                }
            }
            FFT(bRS); FFT(bBorrow);
            double rFFT = 0.0;
            for (int k = 0; k < Mfft; k++) {
                double ang = -2.0 * Math.PI * ((long)X0 * k % Mfft) / Mfft;
                rFFT += (bBorrow[k] * bRS[k] * new Complex(Math.Cos(ang), Math.Sin(ang))).Real / Mfft;
            }
            Console.WriteLine(string.Format("Rank-4 Borrow MPO 2N={0,5}: BitwiseMismatches={1} | R_RS/2N={2:F6} vs Direct R/2N={3:F6} (Err={4:E2})",
                X0, mpoErr, rFFT / X0, exactR / X0, Math.Abs(rFFT - exactR) / X0));
        }

        Console.WriteLine("\n=== Section 7.1: 5-Smooth Dyadic Farey Arc Decay vs. Fractal Bulk (2N = 2^L, L = 12, 14, 16) ===");
        foreach (int L in new int[] { 12, 14, 16 }) {
            int X0 = 1 << L;
            int Mfft = 1 << (L + 2);
            double sqX = Math.Sqrt(X0);
            bool[] isSmoothArc = new bool[Mfft];
            foreach (int d in new int[] { 1, 3, 5 }) {
                for (int r = 0; ; r++) {
                    int q = d * (1 << r);
                    if (q > (int)Math.Floor(sqX)) break;
                    double bw = 1.0 / (q * sqX);
                    for (int a = 0; a <= q; a++) {
                        if (a > 0 && a < q && Gcd(a, q) != 1) continue;
                        if ((a == 0 || a == q) && q > 1) continue;
                        int kLo = Math.Max(0, (int)Math.Ceiling((a / (double)q - bw) * Mfft));
                        int kHi = Math.Min(Mfft - 1, (int)Math.Floor((a / (double)q + bw) * Mfft));
                        for (int k = kLo; k <= kHi; k++) isSmoothArc[k] = true;
                    }
                }
            }
            Complex[] bTM = new Complex[Mfft], bCarry = new Complex[Mfft];
            for (int m = 2; m < X0; m++) {
                if (lam[m] == 0) continue;
                int carries = 0;
                for (int j = 1; j <= L + 1; j++) { int mask = (1 << j) - 1; if ((m & mask) > (X0 & mask)) carries++; }
                bTM[m] = new Complex(lam[m] * ((PopCount(m) % 2 == 0) ? 1.0 : -1.0), 0);
                bCarry[m] = new Complex(lam[m] * (((PopCount(m) + carries) % 2 == 0) ? 1.0 : -1.0), 0);
            }
            FFT(bTM); FFT(bCarry);
            double sgn2N = (PopCount(X0) % 2 == 0) ? 1.0 : -1.0;
            double majKS = 0.0, minKS = 0.0, da = 1.0 / Mfft;
            for (int k = 0; k < Mfft; k++) {
                double ang = -2.0 * Math.PI * ((long)X0 * k % Mfft) / Mfft;
                Complex ph = new Complex(Math.Cos(ang), Math.Sin(ang));
                double vks = sgn2N * da * (bCarry[k] * bTM[k] * ph).Real;
                if (isSmoothArc[k]) majKS += vks; else minKS += vks;
            }
            Console.WriteLine(string.Format("L={0,2} (2^L={1,5}): SmoothDyadic/2^L={2:+0.0000;-0.0000} ({3:F1}%), FractalBulk/2^L={4:+0.0000;-0.0000}",
                L, X0, majKS / X0, 100.0 * majKS / (majKS + minKS), minKS / X0));
        }
    }
}
"@

Add-Type -TypeDefinition $code -Language CSharp -ReferencedAssemblies "System.Numerics.dll"
[Paper1Repro]::Run()
