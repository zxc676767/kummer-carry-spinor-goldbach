# Universal Kummer-Carry Spinor Duality, Major-Arc Annihilation, and Fractal Spectral Transfer (Lean 4 Formalization)

Complete `Lean 4 v4.15.0` + `Mathlib4 v4.15.0` (`autoImplicit = false`) machine-checked formal verification, self-contained `amsart` LaTeX manuscript, and numerical table reproduction script for:

> **Universal Kummer--Carry Spinor Duality, Unconditional Major-Arc Annihilation, and Fractal Spectral Transfer for Binary Additive Prime Problems**

## Repository Layout

- `paper/kummer_carry_spinor_goldbach.tex`: Self-contained `amsart` LaTeX manuscript (`6` unconditional main theorems in ZFC, `Lemmas 3.1 & 5.1`, and `Section 7` intrinsic structural barrier analysis).
- `GoldbachZfcReduction/Paper1CarryMpoAndWalshParity.lean`: Complete proof of **Theorem 1.1(1)-(3)** (direct-sum bit-embedding rank barrier `rank(V^T M V) <= 2L < 2N - 1 = rank(G_{2N})` for all `2N >= 12`, exact bond-dimension-`2` spinor Carry-MPO representation of `R_odd(2N)`, `2N = 2^k` internal carry freeze, and Walsh-Hadamard parity-weighted square identity).
- `GoldbachZfcReduction/Paper1KummerDualityAndCarryRuns.lean`: Complete proofs of **Lemma 3.1**, **Theorem 1.2**, **Theorem 1.3**, **Lemma 5.1**, and **Theorem 1.4** (Kummer base-`2` carry sum, Goldbach hyperplane threshold decoupling, Lebesgue `intervalIntegral` circle-method duality, polynomial and Siegel-Walfisz rational-arc measure bounds and power-saving annihilation, minor-arc singular-series transfer, cyclic-interval DFT inversion and `l^1` bound `<= 1 + log M` for all `M >= 2`, and `2`-adic carry-run induction `||F(W; J, alpha)|| <= (2 L^2)^(s_2(W) - 1) B_0`).
- `GoldbachZfcReduction/Paper1RieszCosetsAndRudinShapiroMpo.lean`: Complete proofs of **Theorem 1.5** and **Theorem 1.6** (exact Riesz-product dyadic-triadic coset identity `2 * 3^L` and `(1/2) * 3^L * (4/3)^k`, sub-square-root fractal bound `<= 2 * (sqrt 3)^L` vs. full cascade `2 * 2^L`, `11`-block Rudin-Shapiro recursion and parallelogram conservation `||P_L||^2 + ||Q_L||^2 = 2^(L+1)`, Heisenberg supremum bound `<= sqrt 2 * (sqrt 2)^L`, exact `L^4` kurtosis `4/3 - (-1)^L / (3 * 2^L)`, and exact bond-dimension-`4` borrow-memory MPO representation and circle-method duality).
- `VerifyPaper1Axioms.lean`: Kernel `#print axioms` audit across all `45` top-level theorems in the three modules (`[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero custom `axiom`, zero `opaque`, zero `native_decide`).
- `scripts/reproduce_tables.ps1`: Standalone PowerShell/C# numerical verification script reproducing `Tables 1-2` and `Theorems 1.5-1.6`.

## Building and Verifying Locally

Requires `elan` (`leanprover/lean4:v4.15.0` is selected automatically via `lean-toolchain`):

```bash
lake exe cache get
lake build
lake env lean -DautoImplicit=false VerifyPaper1Axioms.lean
```

To reproduce all numerical tables on Windows PowerShell:

```powershell
powershell -ExecutionPolicy Bypass -File .\scripts\reproduce_tables.ps1
```