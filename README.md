# Universal Kummer-Carry Spinor Duality, Major-Arc Annihilation, and Fractal Spectral Transfer (Lean 4 Formalization)

`Lean 4 v4.15.0` + `Mathlib4 v4.15.0` (`autoImplicit = false`) formalization, self-contained anonymous `amsart` LaTeX preprint, and deterministic numerical table reproduction script for:

> **Universal Kummer--Carry Spinor Duality, Unconditional Major-Arc Annihilation, and Fractal Spectral Transfer for Binary Additive Prime Problems**

## Repository Layout

- `paper/kummer_carry_spinor_goldbach.tex`: Self-contained `amsart` LaTeX manuscript (`6` main theorems in ZFC, `Lemmas 3.1 & 5.1`, and `Section 7` intrinsic structural limitation analysis).
- `GoldbachZfcReduction/Paper1CarryMpoAndWalshParity.lean`: Unconditional proof of **Theorem 1.1(1)--(3)** (direct-sum bit-embedding rank barrier `rank(V^T M V) <= 2L < 2N - 1 = rank(G_{2N})` for all `2N >= 12`, exact bond-dimension-`2` spinor Carry-MPO representation of `R_odd(2N)`, `2N = 2^k` internal carry freeze, and Walsh-Hadamard parity-weighted square and odd-Hamming zeroing identities).
- `GoldbachZfcReduction/Paper1KummerDualityAndCarryRuns.lean`: Proofs of **Lemma 3.1**, **Theorem 1.2**, **Theorem 1.3**, **Lemma 5.1**, and **Theorem 1.4** (Kummer base-`2` carry sum, Goldbach hyperplane threshold decoupling, Lebesgue `intervalIntegral` circle-method duality, unitary Parseval identity, rational-arc union measure bound `meas(M(Q, Delta)) <= Q * Delta / N`, polynomial and Siegel-Walfisz arc annihilation and minor-arc singular-series transfer reductions, cyclic-interval DFT inversion and `l^1` bound `<= 1 + log M` for all `M >= 2`, and `2`-adic carry-run induction `||F(W; J, alpha)|| <= (2 L^2)^(s_2(W) - 1) B_0`).
- `GoldbachZfcReduction/Paper1RieszCosetsAndRudinShapiroMpo.lean`: Proofs of **Theorem 1.5** and **Theorem 1.6** (exact Riesz-product dyadic-triadic coset identity `2 * 3^L` and `(1/2) * 3^L * (4/3)^k`, sub-square-root fractal bound `<= 2 * (sqrt 3)^L` vs. full cascade `2 * 2^L`, `11`-block Rudin-Shapiro recursion and parallelogram conservation `||P_L||^2 + ||Q_L||^2 = 2^(L+1)`, Heisenberg supremum bound `<= sqrt 2 * (sqrt 2)^L`, exact `L^4` kurtosis `4/3 - (-1)^L / (3 * 2^L)`, and exact bond-dimension-`4` borrow-memory MPO representation and circle-method duality).
- `VerifyPaper1Axioms.lean`: Kernel `#print axioms` audit across all `46` top-level theorems in the three modules (`[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero custom `axiom`, zero `opaque`, zero `native_decide`).
- `scripts/reproduce_tables.ps1`: Standalone PowerShell/C# numerical verification script reproducing `Tables 1--2`, `Theorems 1.5--1.6`, and `Section 7.1` `5`-smooth dyadic Farey arc decay.

## Foundational & Formalization Scope

This repository separates unconditional algebraic/analytic theorems proved from scratch in the Lean 4.15.0 kernel from asymptotic corollaries taking published external theorems (Mauduit--Rivat 2010, Mauduit--Rivat 2015, and Siegel--Walfisz) as explicit theorem premises (`Prop` parameters):

1. **Proved Unconditionally from Scratch in Lean 4.15.0**:
   - **Theorem 1.1(1)--(3)**: Direct-sum rank barrier (`paper1_thm1_1_direct_sum_rank_barrier`), exact bond-dimension-`2` spinor Carry-MPO contraction (`paper1_thm1_1_bond_dim_two_carry_mpo`), `2N = 2^k` carry freeze (`carryMpo_pow_two_internal_carry_freeze`), and Walsh-Hadamard parity laws (`paper1_thm1_1_walsh_goldbach_pow_two`, `paper1_thm1_1_odd_hamming_walsh_zero`).
   - **Lemma 3.1 & Theorem 1.2(1)--(2)**: Base-`2` Kummer carry sum (`paper1_lem3_1_kummer_carry_sum`), hyperplane threshold reduction (`paper1_lem3_1_hyperplane_carry_threshold`), phase decoupling (`paper1_thm1_2_hyperplane_phase_decoupling`), universal Lebesgue circle-method duality (`paper1_thm1_2_universal_kummer_duality`), unitary Parseval identity (`parseval_S_carry_eq`), and Lebesgue measure bound `rationalArcUnion_volume_le`.
   - **Lemma 5.1 & Theorem 1.4 Inductive Core**: Discrete cyclic-interval DFT inversion and sharp `l^1` bound `<= 1 + log M` for all `M >= 2` (`paper1_lem5_1_cyclic_interval_fourier_l1`), carry-run bit-flip identity `s2_add_pow_two_oneRun`, and the inductive `2`-adic carry-run amplification bound `paper1_thm1_4_carry_run_induction` (`||F(W; J, alpha)|| <= (2 L^2)^(s_2(W) - 1) B_0`).
   - **Theorem 1.5(1)--(2) & Theorem 1.6(1)--(2) Algebraic/Fourier Core**: Riesz-product factorization, discrete shifted Parseval identity, closed-form dyadic-triadic coset sum (`paper1_thm1_5_riesz_coset_identity`), sub-square-root fractal bound (`paper1_thm1_5_subsqrt_dyadic_bound`), Rudin-Shapiro parallelogram law, Heisenberg bound (`paper1_thm1_6_heisenberg_sup_bound`), exact `L^4` kurtosis `4/3 - (-1)^L / (3 * 2^L)` (`paper1_thm1_6_exact_L4_kurtosis`), exact bond-dimension-`4` borrow-memory MPO (`paper1_thm1_6_bond_dim_four_borrow_mpo`), and Rudin-Shapiro circle-method duality (`paper1_thm1_6_rudin_shapiro_circle_duality`).
2. **Explicit Literature Premise Reductions**:
   - **Mauduit--Rivat (2010, Sections 4--7) & Siegel--Walfisz (Vaughan 1997, Section 3.1)**: In `Theorem 1.3` (`paper1_thm1_3_small_measure_annihilation`, `paper1_thm1_3_polynomial_arc_annihilation`, `paper1_thm1_3_siegel_walfisz_kill`, `paper1_thm1_3_minor_arc_transfer`) and `Theorem 1.4` (`paper1_thm1_4_global_Linfty_bound`, `paper1_thm1_4_double_power_saving`), the uniform Thue-Morse prime supremum bound `||S_TM(alpha)|| <= C_MR * N^(1 - sigma_0)` (resp. interval bound `B_0 <= C_MR * N^(1 - sigma_0)`) and the Siegel-Walfisz major-arc integral evaluation are passed as explicit hypotheses (`hTM`, `hB0`, `hSW`), and Lean verifies the Cauchy-Schwarz measure reductions, minor-arc singular-series transfer, and `2 * sigma_0` exponent doubling from those premises.
   - **Mauduit--Rivat (2015, Theorem 1)**: In `Theorem 1.6(2)` (`paper1_thm1_6_rudin_shapiro_polynomial_arc_annihilation`), the Rudin-Shapiro prime Fourier bound `||S_RS(alpha)|| <= C_RS * N^(1 - sigma_RS)` is passed as an explicit hypothesis `hRS`.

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
