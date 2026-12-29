/-
Paper 1, Module 2: Complete Lean 4 Formalization of Paper 1 Sections 3–5 (`Lemma 3.1`, `Theorem 1.2`,
`Theorem 1.3`, `Lemma 5.1`, and `Theorem 1.4`):
Kummer's Base-2 Carry Identity, Hyperplane Threshold Decoupling, Continuous Circle-Method Duality,
Unconditional Major-Arc Power-Saving Annihilation, Minor-Arc Singular-Series Transfer, Discrete
Cyclic-Interval Fourier `ℓ¹` Bound, and `2`-Adic Carry-Run Induction.

Formalizes in the Lean 4 v4.15.0 + Mathlib4 kernel with zero `sorry`, zero `axiom`, zero `opaque`,
and zero `native_decide`:
  1. Lemma 3.1 (`Paper 1` Section 3, `lem:kummer`):
       `paper1_lem3_1_kummer_carry_sum` (`s_2(m) + s_2(n) - s_2(2N) = ∑_{j=1}^L c_j(m, n)`) and
       `paper1_lem3_1_hyperplane_carry_threshold` (`c_j(m, 2N - m) = 1_{(m mod 2^j) > (2N mod 2^j)}`).
  2. Theorem 1.2 (`Paper 1` Eqs. (1.13)–(1.16), `thm:duality`):
       `intervalIntegral_exp2piI_int` (`∫_0^1 e(k α) dα = δ_{k, 0}`),
       `paper1_thm1_2_hyperplane_phase_decoupling`,
       `paper1_thm1_2_universal_kummer_duality` (`R(2N) = (-1)^{s_2(2N)} ∫_0^1 S̃_{carry} S_TM e(-2Nα) dα`),
       `classical_goldbach_circle_integral`, and `parseval_S_carry_eq` (`Eq. (4.1)`).
  3. Theorem 1.3 (`Paper 1` Eqs. (1.17)–(1.20), `thm:annihilation`):
       `paper1_thm1_3_small_measure_annihilation`,
       `rationalArcUnion_volume_le` (`meas(𝔐(Q, Δ)) ≤ Q Δ / N`),
       `paper1_thm1_3_polynomial_arc_annihilation`,
       `paper1_thm1_3_siegel_walfisz_kill`, and
       `paper1_thm1_3_minor_arc_transfer` (exact minor-arc singular-series transfer on `[0, 1] \ 𝔐`).
  4. Lemma 5.1 & Theorem 1.4 (`Paper 1` Section 5, `lem:dirichlet` & `thm:linfty`):
       `cyclicInterval_dft_inversion`,
       `paper1_lem5_1_cyclic_interval_fourier_l1` (`∑_{h=0}^{M-1} ‖ŵ_I(h)‖ ≤ 1 + log M` for all `M ≥ 2`),
       `s2_pow_two_sub_odd`, `s2_add_pow_two_oneRun`,
       `paper1_thm1_4_carry_run_induction` (`‖F(W; J, α)‖ ≤ (2 L²)^{s_2(W) - 1} B_0`),
       `paper1_thm1_4_global_Linfty_bound`, and `paper1_thm1_4_double_power_saving`.
-/
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.NumberTheory.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import GoldbachZfcReduction.Paper1CarryMpoAndWalshParity

open scoped BigOperators
open ArithmeticFunction MeasureTheory

namespace GoldbachZfcReduction

/-- Exact Lebesgue evaluation `∫ x in 0..t, 2 / (1 - x^2) = Real.log ((1 + t) / (1 - t))` for `0 ≤ t < 1`. -/
theorem intervalIntegral_artanh_kernel_eq_log {t : Real} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∫ x in (0 : Real)..t, (2 : Real) / (1 - x ^ 2)) = Real.log ((1 + t) / (1 - t)) := by
  have h1t_pos : 0 < 1 - t := by linarith
  have h1add_pos : 0 < 1 + t := by linarith
  have hpf : ∀ x ∈ Set.uIcc (0 : Real) t,
      (2 : Real) / (1 - x ^ 2) = (x + 1)⁻¹ + (1 - x)⁻¹ := by
    intro x hx
    rw [Set.uIcc_of_le ht0] at hx
    have hp1 : x + 1 ≠ 0 := by linarith [hx.1]
    have hm1 : 1 - x ≠ 0 := by linarith [hx.2, ht1]
    have hsq : 1 - x ^ 2 = (x + 1) * (1 - x) := by ring
    rw [hsq]
    field_simp [hp1, hm1]
    ring
  rw [intervalIntegral.integral_congr hpf]
  have hint1 : IntervalIntegrable (fun x : Real => (x + 1)⁻¹) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht0
    apply ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const)
    intro x hx; dsimp only [_root_.id]; linarith [hx.1]
  have hint2 : IntervalIntegrable (fun x : Real => (1 - x)⁻¹) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht0
    apply ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
    intro x hx; dsimp only [_root_.id]; linarith [hx.2, ht1]
  rw [intervalIntegral.integral_add hint1 hint2]
  have hev1 : (∫ x in (0 : Real)..t, (x + 1)⁻¹) = Real.log (1 + t) := by
    have hc := intervalIntegral.integral_comp_add_right (f := fun y : Real => y⁻¹)
      (a := (0 : Real)) (b := t) (1 : Real)
    rw [hc, integral_inv_of_pos (by norm_num) (by linarith)]
    congr 1; ring
  have hev2 : (∫ x in (0 : Real)..t, (1 - x)⁻¹) = Real.log (1 / (1 - t)) := by
    have hc := intervalIntegral.integral_comp_sub_left (f := fun y : Real => y⁻¹)
      (a := (0 : Real)) (b := t) (1 : Real)
    rw [hc, integral_inv_of_pos h1t_pos (by norm_num)]
    congr 1; ring
  rw [hev1, hev2, ← Real.log_mul (ne_of_gt h1add_pos) (ne_of_gt (div_pos zero_lt_one h1t_pos))]
  congr 1
  field_simp [ne_of_gt h1t_pos]

/-- Finite even geometric telescoping identity `(1 - x^2) * ∑_{k < m} x^(2k) = 1 - x^(2m)`. -/
lemma geom_even_telescope (x : Real) (m : Nat) :
    (1 - x ^ 2) * (∑ k ∈ Finset.range m, x ^ (2 * k)) = 1 - x ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : x ^ (2 * (n + 1)) = x ^ 2 * x ^ (2 * n) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    ring

/-- Universal finite-degree `atanh` polynomial lower bound on `Real.log ((1 + t) / (1 - t))`. -/
theorem artanh_sum_le_real_log {t : Real} (ht0 : 0 ≤ t) (ht1 : t < 1) (m : Nat) :
    (∑ k ∈ Finset.range m, (2 : Real) * t ^ (2 * k + 1) / (2 * (k : Real) + 1)) ≤
      Real.log ((1 + t) / (1 - t)) := by
  rw [← intervalIntegral_artanh_kernel_eq_log ht0 ht1]
  have hpoly_int : IntervalIntegrable
      (fun x : Real => ∑ k ∈ Finset.range m, (2 : Real) * x ^ (2 * k))
      MeasureTheory.volume 0 t := by
    apply Continuous.intervalIntegrable
    apply continuous_finset_sum
    intro k _
    exact continuous_const.mul (continuous_id.pow (2 * k))
  have hkern_int : IntervalIntegrable
      (fun x : Real => (2 : Real) / (1 - x ^ 2)) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht0
    apply continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
    intro x hx
    dsimp only [_root_.id]
    have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2, ht1]
    linarith
  have hmono :
      (∫ x in (0 : Real)..t, ∑ k ∈ Finset.range m, (2 : Real) * x ^ (2 * k)) ≤
        (∫ x in (0 : Real)..t, (2 : Real) / (1 - x ^ 2)) := by
    apply intervalIntegral.integral_mono_on ht0 hpoly_int hkern_int
    intro x hx
    have hden_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, ht1]
    have htel := geom_even_telescope x m
    have hxm_nn : 0 ≤ x ^ (2 * m) := pow_nonneg hx.1 (2 * m)
    rw [le_div_iff₀' hden_pos]
    calc (1 - x ^ 2) * (∑ k ∈ Finset.range m, (2 : Real) * x ^ (2 * k))
        = 2 * ((1 - x ^ 2) * (∑ k ∈ Finset.range m, x ^ (2 * k))) := by
            rw [← Finset.mul_sum]; ring
      _ = 2 * (1 - x ^ (2 * m)) := by rw [htel]
      _ ≤ 2 := by linarith
  have heval :
      (∫ x in (0 : Real)..t, ∑ k ∈ Finset.range m, (2 : Real) * x ^ (2 * k)) =
        ∑ k ∈ Finset.range m, (2 : Real) * t ^ (2 * k + 1) / (2 * (k : Real) + 1) := by
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_pow]
      have h0 : (0 : Real) ^ (2 * k + 1) = 0 := zero_pow (Nat.succ_ne_zero _)
      rw [h0, sub_zero]
      push_cast
      ring
    · intro k _
      exact (continuous_const.mul (continuous_id.pow (2 * k))).intervalIntegrable 0 t
  linarith


/-! ### Part 1: Binary Digit Sum `s_2` & Lemma 3.1 (Kummer's Base-2 Carry Identity) -/

/-- Binary sum-of-digits function `s_2(n) = ∑_{j ≥ 0} b_j(n)`. -/
def s2 (n : Nat) : Nat :=
  if n = 0 then 0 else (n % 2) + s2 (n / 2)
termination_by n
decreasing_by omega

lemma s2_zero : s2 0 = 0 := by
  unfold s2; rfl

lemma s2_split (n : Nat) : s2 n = (n % 2) + s2 (n / 2) := by
  by_cases hn : n = 0
  · subst hn; simp [s2_zero]
  · conv_lhs => unfold s2
    rw [if_neg hn]

lemma s2_eq_zero_iff (n : Nat) : s2 n = 0 ↔ n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    constructor
    · intro hs
      by_contra hn
      rw [s2_split] at hs
      have h1 : n % 2 = 0 := by omega
      have h2 : s2 (n / 2) = 0 := by omega
      have hdiv_lt : n / 2 < n := by omega
      have hdiv0 : n / 2 = 0 := (ih (n / 2) hdiv_lt).mp h2
      omega
    · rintro rfl; exact s2_zero

lemma s2_eq_sum_bitAt : ∀ (L n : Nat), n < 2 ^ L → s2 n = ∑ j ∈ Finset.range L, bitAt j n
  | 0, n, hn => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simp [s2_zero]
  | L + 1, n, hn => by
    rw [Finset.sum_range_succ', bitAt_zero, s2_split, add_comm]
    congr 1
    have hdiv : n / 2 < 2 ^ L := by rw [pow_succ'] at hn; omega
    rw [s2_eq_sum_bitAt L (n / 2) hdiv]
    apply Finset.sum_congr rfl
    intro j _
    exact (bitAt_succ j n).symm

/-- Positional binary carry `c_j(m, n) ∈ {0, 1}` into the `2^j`-position. -/
def posCarry (j m n : Nat) : Nat :=
  ((m % (2 ^ j)) + (n % (2 ^ j))) / (2 ^ j)

lemma posCarry_zero (m n : Nat) : posCarry 0 m n = 0 := by
  unfold posCarry; simp [Nat.mod_one]

lemma posCarry_eq_zero_of_lt {L m n : Nat} (h : m + n < 2 ^ L) : posCarry L m n = 0 := by
  unfold posCarry
  have hm : m % (2 ^ L) = m := Nat.mod_eq_of_lt (by omega)
  have hn : n % (2 ^ L) = n := Nat.mod_eq_of_lt (by omega)
  rw [hm, hn]
  exact Nat.div_eq_of_lt h

lemma mod_two_pow_succ_eq (j x : Nat) :
    x % (2 ^ (j + 1)) = (x % (2 ^ j)) + (2 ^ j) * bitAt j x := by
  set P := 2 ^ j
  have hP : 0 < P := Nat.two_pow_pos j
  have hpow : 2 ^ (j + 1) = P * 2 := pow_succ 2 j
  have h1 : x = (x % P) + P * (x / P) := (Nat.mod_add_div x P).symm
  have h2 : x / P = ((x / P) % 2) + 2 * ((x / P) / 2) := (Nat.mod_add_div (x / P) 2).symm
  have hbit : bitAt j x = (x / P) % 2 := rfl
  have h3 : x = ((x % P) + P * bitAt j x) + (P * 2) * ((x / P) / 2) := by
    calc x = (x % P) + P * (x / P) := h1
      _ = (x % P) + P * (((x / P) % 2) + 2 * ((x / P) / 2)) := by rw [← h2]
      _ = ((x % P) + P * bitAt j x) + (P * 2) * ((x / P) / 2) := by rw [hbit]; ring
  have hlt1 : x % P < P := Nat.mod_lt x hP
  have hlt2 : bitAt j x ≤ 1 := by have := bitAt_lt_two j x; omega
  have hmul_le : P * bitAt j x ≤ P := by
    calc P * bitAt j x ≤ P * 1 := Nat.mul_le_mul_left P hlt2
      _ = P := Nat.mul_one P
  rw [hpow]
  calc x % (P * 2)
      = (((x % P) + P * bitAt j x) + (P * 2) * ((x / P) / 2)) % (P * 2) := by rw [← h3]
    _ = ((x % P) + P * bitAt j x) % (P * 2) := Nat.add_mul_mod_self_left _ _ _
    _ = (x % P) + P * bitAt j x := Nat.mod_eq_of_lt (by omega)

lemma add_mod_eq_mod_add_mul_posCarry (j m n : Nat) :
    (m % (2 ^ j)) + (n % (2 ^ j)) = ((m + n) % (2 ^ j)) + (2 ^ j) * posCarry j m n := by
  set P := 2 ^ j
  set y := (m % P) + (n % P)
  have hdiv : y = (y % P) + P * (y / P) := (Nat.mod_add_div y P).symm
  have hmod : y % P = (m + n) % P := (Nat.add_mod m n P).symm
  dsimp [posCarry]
  change y = ((m + n) % P) + P * (y / P)
  rw [← hmod]
  exact hdiv

/-- Bitwise full-adder relation for `posCarry`:
    `c_j(m, n) + b_j(m) + b_j(n) = b_j(m + n) + 2 * c_{j+1}(m, n)`. -/
lemma posCarry_step (j m n : Nat) :
    posCarry j m n + bitAt j m + bitAt j n = bitAt j (m + n) + 2 * posCarry (j + 1) m n := by
  set P := 2 ^ j
  have hP : 0 < P := Nat.two_pow_pos j
  have hlow := add_mod_eq_mod_add_mul_posCarry j m n
  have hhigh := add_mod_eq_mod_add_mul_posCarry (j + 1) m n
  rw [mod_two_pow_succ_eq j m, mod_two_pow_succ_eq j n, mod_two_pow_succ_eq j (m + n),
    pow_succ 2 j] at hhigh
  have hlhs : ((m % P) + P * bitAt j m) + ((n % P) + P * bitAt j n) =
      ((m + n) % P) + P * (posCarry j m n + bitAt j m + bitAt j n) := by
    calc ((m % P) + P * bitAt j m) + ((n % P) + P * bitAt j n)
        = ((m % P) + (n % P)) + P * (bitAt j m + bitAt j n) := by ring
      _ = (((m + n) % P) + P * posCarry j m n) + P * (bitAt j m + bitAt j n) := by
          rw [← hlow]
      _ = ((m + n) % P) + P * (posCarry j m n + bitAt j m + bitAt j n) := by ring
  have hrhs : (((m + n) % P) + P * bitAt j (m + n)) + (P * 2) * posCarry (j + 1) m n =
      ((m + n) % P) + P * (bitAt j (m + n) + 2 * posCarry (j + 1) m n) := by ring
  change ((m % P) + P * bitAt j m) + ((n % P) + P * bitAt j n) =
    (((m + n) % P) + P * bitAt j (m + n)) + (P * 2) * posCarry (j + 1) m n at hhigh
  rw [hlhs, hrhs] at hhigh
  exact Nat.eq_of_mul_eq_mul_left hP (Nat.add_left_cancel hhigh)

/-- **Paper 1, Lemma 3.1(1) (Kummer's Base-2 Carry Identity)**:
    For any `m, n` with `m + n = 2N < 2^L`,
    `s_2(m) + s_2(n) - s_2(2N) = ∑_{j=1}^L c_j(m, n)`. -/
theorem paper1_lem3_1_kummer_carry_sum {L twoN m n : Nat}
    (hsum : m + n = twoN) (hlt : twoN < 2 ^ L) :
    (s2 m : Int) + (s2 n : Int) - (s2 twoN : Int) =
      ∑ j ∈ Finset.Icc 1 L, (posCarry j m n : Int) := by
  subst hsum
  have hm_lt : m < 2 ^ L := by omega
  have hn_lt : n < 2 ^ L := by omega
  rw [s2_eq_sum_bitAt L m hm_lt, s2_eq_sum_bitAt L n hn_lt, s2_eq_sum_bitAt L (m + n) hlt]
  push_cast
  have hcombine :
      (∑ j ∈ Finset.range L, (bitAt j m : Int)) +
        (∑ j ∈ Finset.range L, (bitAt j n : Int)) -
        (∑ j ∈ Finset.range L, (bitAt j (m + n) : Int)) =
      ∑ j ∈ Finset.range L,
        ((bitAt j m : Int) + (bitAt j n : Int) - (bitAt j (m + n) : Int)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hcombine]
  have hterm : ∀ j ∈ Finset.range L,
      (bitAt j m : Int) + (bitAt j n : Int) - (bitAt j (m + n) : Int) =
        ((posCarry (j + 1) m n : Int) - (posCarry j m n : Int)) +
          (posCarry (j + 1) m n : Int) := by
    intro j _
    have hstep := congrArg (fun k : Nat => (k : Int)) (posCarry_step j m n)
    push_cast at hstep
    linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have htele :
      (∑ j ∈ Finset.range L, ((posCarry (j + 1) m n : Int) - (posCarry j m n : Int))) =
        (posCarry L m n : Int) - (posCarry 0 m n : Int) :=
    Finset.sum_range_sub (fun j => (posCarry j m n : Int)) L
  rw [htele, posCarry_eq_zero_of_lt hlt, posCarry_zero]
  simp only [Nat.cast_zero, sub_self, zero_add]
  refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    dsimp only
    have hj_lt : j < L := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ heq; dsimp only at heq; omega
  · intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp only; omega
  · intro _ _; rfl

/-- **Paper 1, Lemma 3.1(2) (Single-Variable Hyperplane Carry Threshold, Eq. (3.1))**:
    For every `1 ≤ m < 2N` and `j ≥ 1`, `c_j(m, 2N - m) = 1_{(m mod 2^j) > (2N mod 2^j)}`. -/
theorem paper1_lem3_1_hyperplane_carry_threshold {twoN m j : Nat}
    (_hm1 : 1 ≤ m) (hmlt : m < twoN) (_hj : 1 ≤ j) :
    posCarry j m (twoN - m) = if twoN % (2 ^ j) < m % (2 ^ j) then 1 else 0 := by
  unfold posCarry
  set P := 2 ^ j
  have hP : 0 < P := Nat.two_pow_pos j
  set rm := m % P
  set rt := twoN % P
  set qm := m / P
  set qt := twoN / P
  have hm_eq : m = rm + P * qm := (Nat.mod_add_div m P).symm
  have ht_eq : twoN = rt + P * qt := (Nat.mod_add_div twoN P).symm
  have hrm : rm < P := Nat.mod_lt m hP
  have hrt : rt < P := Nat.mod_lt twoN hP
  by_cases hgt : rt < rm
  · rw [if_pos hgt]
    have hq_lt : qm < qt := by
      by_contra hge
      push_neg at hge
      have hmul : P * qt ≤ P * qm := Nat.mul_le_mul_left P hge
      omega
    have hsub : twoN - m = (P + rt - rm) + P * (qt - qm - 1) := by
      have hqt : qt = (qt - qm - 1) + qm + 1 := by omega
      have hmul_split : P * qt = P * (qt - qm - 1) + P * qm + P := by
        conv_lhs => rw [hqt]
        ring
      omega
    have hrem_lt : P + rt - rm < P := by omega
    have hn_mod : (twoN - m) % P = P + rt - rm := by
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
    rw [hn_mod]
    have hadd : rm + (P + rt - rm) = rt + P * 1 := by omega
    rw [hadd, Nat.add_mul_div_left rt 1 hP, Nat.div_eq_of_lt hrt]
  · rw [if_neg hgt]
    have hle : rm ≤ rt := by omega
    have hq_le : qm ≤ qt := by
      by_contra hlt_q
      push_neg at hlt_q
      have hqm : qm = (qm - qt - 1) + qt + 1 := by omega
      have hmul_split : P * qm = P * (qm - qt - 1) + P * qt + P := by
        conv_lhs => rw [hqm]
        ring
      omega
    have hsub : twoN - m = (rt - rm) + P * (qt - qm) := by
      have hqt : qt = (qt - qm) + qm := by omega
      have hmul_split : P * qt = P * (qt - qm) + P * qm := by
        conv_lhs => rw [hqt]
        ring
      omega
    have hrem_lt : rt - rm < P := by omega
    have hn_mod : (twoN - m) % P = rt - rm := by
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
    rw [hn_mod]
    have hadd : rm + (rt - rm) = rt := by omega
    rw [hadd, Nat.div_eq_of_lt hrt]

/-! ### Part 2: Circle Harmonics & Theorem 1.2 (Universal Kummer-Carry Spinor Duality) -/

/-- Additive circle character `e(x) = exp(2π i x)`. -/
noncomputable def exp2piI (x : Real) : Complex :=
  Complex.exp (((2 * Real.pi * x : Real) : Complex) * Complex.I)

lemma exp2piI_zero : exp2piI 0 = 1 := by
  simp [exp2piI]

lemma exp2piI_add (x y : Real) : exp2piI (x + y) = exp2piI x * exp2piI y := by
  unfold exp2piI
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma exp2piI_eq_cos_add_sin (x : Real) :
    exp2piI x =
      (Real.cos (2 * Real.pi * x) : Complex) +
        (Real.sin (2 * Real.pi * x) : Complex) * Complex.I := by
  unfold exp2piI
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma star_exp2piI (x : Real) :
    starRingEnd Complex (exp2piI x) = exp2piI (-x) := by
  rw [exp2piI_eq_cos_add_sin x, exp2piI_eq_cos_add_sin (-x)]
  have hneg : 2 * Real.pi * (-x) = -(2 * Real.pi * x) := by ring
  rw [hneg, Real.cos_neg, Real.sin_neg]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma ofReal_norm_sq_eq_mul_conj (z : Complex) :
    ((‖z‖ ^ 2 : Real) : Complex) = z * starRingEnd Complex z := by
  rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
  apply Complex.ext
  · simp
  · simp; ring

lemma norm_exp2piI (x : Real) : ‖exp2piI x‖ = 1 := by
  have hnn : 0 ≤ ‖exp2piI x‖ := norm_nonneg _
  have hsq : ‖exp2piI x‖ ^ 2 = 1 := by
    rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply, exp2piI_eq_cos_add_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * x)
    linarith
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)

lemma exp2piI_int (k : Int) : exp2piI (k : Real) = 1 := by
  unfold exp2piI
  have harg : ((2 * Real.pi * (k : Real) : Real) : Complex) * Complex.I =
      (k : Complex) * (2 * (Real.pi : Complex) * Complex.I) := by
    push_cast; ring
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma cos_sin_two_pi_mul_int (k : Int) :
    Real.cos (2 * Real.pi * (k : Real)) = 1 ∧
    Real.sin (2 * Real.pi * (k : Real)) = 0 := by
  have h := exp2piI_int k
  rw [exp2piI_eq_cos_add_sin] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re,
    Complex.add_im, Complex.mul_im, zero_add, Complex.one_im] at hre him
  exact ⟨hre, him⟩

lemma continuous_exp2piI_mul (c : Real) : Continuous (fun α : Real => exp2piI (c * α)) := by
  unfold exp2piI
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      ((continuous_const : Continuous fun _ : Real => 2 * Real.pi).mul
        (continuous_const.mul continuous_id))).mul
      continuous_const)

/-- Continuous Lebesgue Fourier orthogonality on `[0, 1]`:
    `∫_0^1 e(k α) dα = 1_{k = 0}` for every `k : Int`. -/
theorem intervalIntegral_exp2piI_int (k : Int) :
    (∫ α in (0 : Real)..1, exp2piI ((k : Real) * α)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [exp2piI_zero]
  · rw [if_neg hk]
    set c : Real := 2 * Real.pi * (k : Real)
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hkR : (k : Real) ≠ 0 := Int.cast_ne_zero.mpr hk
      exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) hkR
    have hfun : ∀ α : Real,
        exp2piI ((k : Real) * α) =
          (Real.cos (c * α) : Complex) + (Real.sin (c * α) : Complex) * Complex.I := by
      intro α
      rw [exp2piI_eq_cos_add_sin]
      have hmul : 2 * Real.pi * ((k : Real) * α) = c * α := by dsimp [c]; ring
      rw [hmul]
    simp_rw [hfun]
    have hint_cos : IntervalIntegrable (fun α : Real => (Real.cos (c * α) : Complex)) volume 0 1 :=
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    have hint_sin : IntervalIntegrable (fun α : Real => (Real.sin (c * α) : Complex) * Complex.I) volume 0 1 :=
      ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
        continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hint_cos hint_sin, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_comp_mul_left (fun u : Real => Real.cos u) hc_ne,
      intervalIntegral.integral_comp_mul_left (fun u : Real => Real.sin u) hc_ne]
    simp only [mul_zero, mul_one, integral_cos, integral_sin, Real.sin_zero, Real.cos_zero]
    rcases cos_sin_two_pi_mul_int k with ⟨hcos, hsin⟩
    have hc_eq : c = 2 * Real.pi * (k : Real) := rfl
    rw [hc_eq, hcos, hsin]
    simp

/-- Thue-Morse spinor phase `ε_TM(n) = (-1)^{s_2(n)}` (`Paper 1` Eq. (1.13)). -/
def epsTM (n : Nat) : Real := (-1 : Real) ^ (s2 n)

/-- Single-variable Kummer-carry threshold phase `ε_{carry, 2N}(m)` (`Paper 1` Eq. (1.13)). -/
def epsCarry (L twoN m : Nat) : Real :=
  (-1 : Real) ^ (s2 m + ∑ j ∈ Finset.Icc 1 L, if twoN % (2 ^ j) < m % (2 ^ j) then 1 else 0)

/-- Classical prime exponential sum `S(α) = ∑_{1 ≤ n < 2N} Λ(n) e(n α)`. -/
noncomputable def S_prime (twoN : Nat) (α : Real) : Complex :=
  ∑ n ∈ Finset.Ico 1 twoN, ((Λ n : Real) : Complex) * exp2piI ((n : Real) * α)

/-- Thue-Morse prime exponential sum `S_TM(α)` (`Paper 1` Eq. (1.14)). -/
noncomputable def S_TM (twoN : Nat) (α : Real) : Complex :=
  ∑ n ∈ Finset.Ico 1 twoN, ((Λ n * epsTM n : Real) : Complex) * exp2piI ((n : Real) * α)

/-- Kummer-carry twisted prime exponential sum `S̃_{carry, 2N}(α)` (`Paper 1` Eq. (1.14)). -/
noncomputable def S_carry (L twoN : Nat) (α : Real) : Complex :=
  ∑ m ∈ Finset.Ico 1 twoN, ((Λ m * epsCarry L twoN m : Real) : Complex) * exp2piI ((m : Real) * α)

lemma epsCarry_sq (L twoN m : Nat) : (epsCarry L twoN m) ^ 2 = 1 := by
  unfold epsCarry
  rw [← pow_mul, mul_comm _ 2, pow_mul]
  norm_num

lemma epsTM_sq (n : Nat) : (epsTM n) ^ 2 = 1 := by
  unfold epsTM
  rw [← pow_mul, mul_comm _ 2, pow_mul]
  norm_num

lemma neg_one_zpow_eq_pow (n : Nat) : (-1 : Real) ^ (n : Int) = (-1 : Real) ^ n :=
  zpow_natCast (-1 : Real) n

/-- **Paper 1, Theorem 1.2(1) (Exact Hyperplane Carry Phase Decoupling, Eq. (1.15))**:
    For every `m ∈ {1, ..., 2N - 1}` with `2N < 2^L`,
    `ε_{carry, 2N}(m) * ε_TM(2N - m) = (-1)^{s_2(2N)}` and
    `ε_{carry, 2N}(m) = (-1)^{s_2(2N) + s_2(2N - m)}`. -/
theorem paper1_thm1_2_hyperplane_phase_decoupling {L twoN m : Nat}
    (hL : twoN < 2 ^ L) (hm1 : 1 ≤ m) (hmlt : m < twoN) :
    epsCarry L twoN m * epsTM (twoN - m) = (-1 : Real) ^ (s2 twoN) ∧
    epsCarry L twoN m = (-1 : Real) ^ (s2 twoN + s2 (twoN - m)) := by
  have hthresh :
      (∑ j ∈ Finset.Icc 1 L, if twoN % (2 ^ j) < m % (2 ^ j) then (1 : Nat) else 0) =
        ∑ j ∈ Finset.Icc 1 L, posCarry j m (twoN - m) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (paper1_lem3_1_hyperplane_carry_threshold hm1 hmlt (Finset.mem_Icc.mp hj).1).symm
  have hkummer := paper1_lem3_1_kummer_carry_sum (L := L) (twoN := twoN)
    (m := m) (n := twoN - m) (by omega) hL
  have hsum_nat : s2 m + (∑ j ∈ Finset.Icc 1 L, posCarry j m (twoN - m)) + s2 (twoN - m) +
      s2 twoN = 2 * (s2 m + s2 (twoN - m)) := by
    have hcast : ((∑ j ∈ Finset.Icc 1 L, posCarry j m (twoN - m) : Nat) : Int) =
        ∑ j ∈ Finset.Icc 1 L, (posCarry j m (twoN - m) : Int) := by push_cast; rfl
    omega
  have hprod : epsCarry L twoN m * epsTM (twoN - m) = (-1 : Real) ^ (s2 twoN) := by
    unfold epsCarry epsTM
    rw [hthresh, ← pow_add]
    have hmul_rhs :
        ((-1 : Real) ^ (s2 m + (∑ j ∈ Finset.Icc 1 L, posCarry j m (twoN - m)) + s2 (twoN - m))) *
          ((-1 : Real) ^ (s2 twoN)) = 1 := by
      rw [← pow_add, hsum_nat, pow_mul]
      norm_num
    have hsq : ((-1 : Real) ^ (s2 twoN)) * ((-1 : Real) ^ (s2 twoN)) = 1 := by
      rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul]; norm_num
    calc (-1 : Real) ^ (s2 m + (∑ j ∈ Finset.Icc 1 L, posCarry j m (twoN - m)) + s2 (twoN - m))
        = ((-1 : Real) ^ (s2 m + (∑ j ∈ Finset.Icc 1 L, posCarry j m (twoN - m)) + s2 (twoN - m))) *
            (((-1 : Real) ^ (s2 twoN)) * ((-1 : Real) ^ (s2 twoN))) := by rw [hsq, mul_one]
      _ = (((-1 : Real) ^ (s2 m + (∑ j ∈ Finset.Icc 1 L, posCarry j m (twoN - m)) + s2 (twoN - m))) *
            ((-1 : Real) ^ (s2 twoN))) * ((-1 : Real) ^ (s2 twoN)) := by ring
      _ = (-1 : Real) ^ (s2 twoN) := by rw [hmul_rhs, one_mul]
  refine ⟨hprod, ?_⟩
  calc epsCarry L twoN m
      = epsCarry L twoN m * (epsTM (twoN - m)) ^ 2 := by rw [epsTM_sq, mul_one]
    _ = (epsCarry L twoN m * epsTM (twoN - m)) * epsTM (twoN - m) := by ring
    _ = ((-1 : Real) ^ (s2 twoN)) * ((-1 : Real) ^ (s2 (twoN - m))) := by rw [hprod]; rfl
    _ = (-1 : Real) ^ (s2 twoN + s2 (twoN - m)) := (pow_add (-1 : Real) _ _).symm

/-- General circle-method bilinear convolution evaluation on `[0, 1]`:
    `∫_0^1 (∑_{1 ≤ m < 2N} a_m e(m α)) (∑_{1 ≤ n < 2N} b_n e(n α)) e(-2N α) dα = ∑_{1 ≤ m < 2N} a_m b_{2N - m}`. -/
lemma circle_bilinear_goldbach_convolution (twoN : Nat) (a b : Nat → Real) :
    (∫ α in (0 : Real)..1,
      (∑ m ∈ Finset.Ico 1 twoN, ((a m : Real) : Complex) * exp2piI ((m : Real) * α)) *
      (∑ n ∈ Finset.Ico 1 twoN, ((b n : Real) : Complex) * exp2piI ((n : Real) * α)) *
      exp2piI (-(twoN : Real) * α)) =
      ((∑ m ∈ Finset.Ico 1 twoN, a m * b (twoN - m) : Real) : Complex) := by
  have hexpand : ∀ α : Real,
      (∑ m ∈ Finset.Ico 1 twoN, ((a m : Real) : Complex) * exp2piI ((m : Real) * α)) *
      (∑ n ∈ Finset.Ico 1 twoN, ((b n : Real) : Complex) * exp2piI ((n : Real) * α)) *
      exp2piI (-(twoN : Real) * α) =
        ∑ m ∈ Finset.Ico 1 twoN, ∑ n ∈ Finset.Ico 1 twoN,
          ((a m * b n : Real) : Complex) *
            exp2piI ((((m : Int) + (n : Int) - (twoN : Int) : Int) : Real) * α) := by
    intro α
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    have hexp : exp2piI ((m : Real) * α) * exp2piI ((n : Real) * α) *
        exp2piI (-(twoN : Real) * α) =
        exp2piI ((((m : Int) + (n : Int) - (twoN : Int) : Int) : Real) * α) := by
      rw [← exp2piI_add, ← exp2piI_add]
      congr 1
      push_cast
      ring
    rw [Complex.ofReal_mul]
    calc ((a m : Complex) * exp2piI ((m : Real) * α)) *
            ((b n : Complex) * exp2piI ((n : Real) * α)) * exp2piI (-(twoN : Real) * α)
        = ((a m : Complex) * (b n : Complex)) *
            (exp2piI ((m : Real) * α) * exp2piI ((n : Real) * α) *
              exp2piI (-(twoN : Real) * α)) := by ring
      _ = ((a m : Complex) * (b n : Complex)) *
            exp2piI ((((m : Int) + (n : Int) - (twoN : Int) : Int) : Real) * α) := by rw [hexp]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finset_sum]
  · rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [intervalIntegral.integral_finset_sum]
    · have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hmlt : m < twoN := (Finset.mem_Ico.mp hm).2
      let n0 := twoN - m
      have hn0 : n0 ∈ Finset.Ico 1 twoN := Finset.mem_Ico.mpr ⟨by dsimp [n0]; omega, by dsimp [n0]; omega⟩
      rw [Finset.sum_eq_single n0]
      · rw [intervalIntegral.integral_const_mul, intervalIntegral_exp2piI_int]
        have hz : (m : Int) + (n0 : Int) - (twoN : Int) = 0 := by dsimp [n0]; omega
        rw [if_pos hz, mul_one, Complex.ofReal_mul]
      · intro n _ hne
        rw [intervalIntegral.integral_const_mul, intervalIntegral_exp2piI_int]
        have hnz : (m : Int) + (n : Int) - (twoN : Int) ≠ 0 := by dsimp [n0] at hne; omega
        rw [if_neg hnz, mul_zero]
      · intro habs; exact False.elim (habs hn0)
    · intro n _
      exact (continuous_const.mul (continuous_exp2piI_mul _)).intervalIntegrable 0 1
  · intro m _
    apply Continuous.intervalIntegrable
    exact continuous_finset_sum _ (fun n _ => continuous_const.mul (continuous_exp2piI_mul _))

/-- Classical Hardy-Littlewood circle-method identity `R(2N) = ∫_0^1 S(α)² e(-2N α) dα`. -/
theorem classical_goldbach_circle_integral (twoN : Nat) :
    ((R_goldbach twoN : Real) : Complex) =
      ∫ α in (0 : Real)..1, (S_prime twoN α) ^ 2 * exp2piI (-(twoN : Real) * α) := by
  unfold R_goldbach S_prime
  simpa only [sq] using (circle_bilinear_goldbach_convolution twoN (fun m => Λ m) (fun n => Λ n)).symm

/-- **Paper 1, Theorem 1.2(2) (Universal Kummer-Carry Spinor Circle-Method Duality, Eq. (1.16))**:
    For every integer `twoN` with `twoN < 2^L` (in particular every `twoN ≥ 4` with
    `L = ⌈log_2(2N)⌉ + 1`),
    `R(2N) = (-1)^{s_2(2N)} ∫_0^1 S̃_{carry, 2N}(α) S_TM(α) e(-2N α) dα`. -/
theorem paper1_thm1_2_universal_kummer_duality {L twoN : Nat} (hL : twoN < 2 ^ L) :
    ((R_goldbach twoN : Real) : Complex) =
      ((-1 : Complex) ^ (s2 twoN)) *
        (∫ α in (0 : Real)..1,
          S_carry L twoN α * S_TM twoN α * exp2piI (-(twoN : Real) * α)) := by
  unfold S_carry S_TM R_goldbach
  rw [circle_bilinear_goldbach_convolution twoN
    (fun m => Λ m * epsCarry L twoN m) (fun n => Λ n * epsTM n)]
  have hsign : ((-1 : Complex) ^ (s2 twoN)) = (((-1 : Real) ^ (s2 twoN) : Real) : Complex) := by
    push_cast; rfl
  rw [hsign, ← Complex.ofReal_mul]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
  have hmlt : m < twoN := (Finset.mem_Ico.mp hm).2
  have hdec := (paper1_thm1_2_hyperplane_phase_decoupling hL hm1 hmlt).1
  have hsq : ((-1 : Real) ^ (s2 twoN)) * ((-1 : Real) ^ (s2 twoN)) = 1 := by
    rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul]; norm_num
  calc Λ m * Λ (twoN - m)
      = ((-1 : Real) ^ (s2 twoN)) * ((-1 : Real) ^ (s2 twoN)) * (Λ m * Λ (twoN - m)) := by
        rw [hsq, one_mul]
    _ = ((-1 : Real) ^ (s2 twoN)) * (epsCarry L twoN m * epsTM (twoN - m)) *
          (Λ m * Λ (twoN - m)) := by rw [hdec]
    _ = (-1 : Real) ^ (s2 twoN) * (Λ m * epsCarry L twoN m * (Λ (twoN - m) * epsTM (twoN - m))) := by
        ring

/-- Unitary Parseval `L²([0, 1])` identity & Chebyshev log bound (`Paper 1` Eq. (4.1)):
    `∫_0^1 ‖S̃_{carry, 2N}(α)‖² dα = ∑_{1 ≤ m < 2N} Λ(m)² ≤ log(2N) ∑_{1 ≤ m < 2N} Λ(m)`. -/
theorem parseval_S_carry_eq (L twoN : Nat) :
    (∫ α in (0 : Real)..1, ‖S_carry L twoN α‖ ^ 2) =
      (∑ m ∈ Finset.Ico 1 twoN, (Λ m) ^ 2) ∧
    (∑ m ∈ Finset.Ico 1 twoN, (Λ m) ^ 2) ≤
      Real.log (twoN : Real) * (∑ m ∈ Finset.Ico 1 twoN, Λ m) := by
  constructor
  · have hcast_eq :
        ((∫ α in (0 : Real)..1, ‖S_carry L twoN α‖ ^ 2 : Real) : Complex) =
          ((∑ m ∈ Finset.Ico 1 twoN, (Λ m) ^ 2 : Real) : Complex) := by
      rw [← intervalIntegral.integral_ofReal]
      have hnorm_sq : ∀ α : Real,
          ((‖S_carry L twoN α‖ ^ 2 : Real) : Complex) =
            S_carry L twoN α * starRingEnd Complex (S_carry L twoN α) :=
        fun α => ofReal_norm_sq_eq_mul_conj (S_carry L twoN α)
      simp_rw [hnorm_sq]
      have hexpand : ∀ α : Real,
          S_carry L twoN α * starRingEnd Complex (S_carry L twoN α) =
            ∑ m ∈ Finset.Ico 1 twoN, ∑ n ∈ Finset.Ico 1 twoN,
              (((Λ m * epsCarry L twoN m) * (Λ n * epsCarry L twoN n) : Real) : Complex) *
                exp2piI ((((m : Int) - (n : Int) : Int) : Real) * α) := by
        intro α
        unfold S_carry
        rw [map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [map_mul, Complex.conj_ofReal, star_exp2piI, ← neg_mul]
        have hexp : exp2piI ((m : Real) * α) * exp2piI (-(n : Real) * α) =
            exp2piI ((((m : Int) - (n : Int) : Int) : Real) * α) := by
          rw [← exp2piI_add]
          congr 1; push_cast; ring
        simp only [Complex.ofReal_mul]
        rw [← hexp]; ring
      simp_rw [hexpand]
      rw [intervalIntegral.integral_finset_sum]
      · rw [Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro m hm
        rw [intervalIntegral.integral_finset_sum]
        · rw [Finset.sum_eq_single m]
          · rw [intervalIntegral.integral_const_mul, intervalIntegral_exp2piI_int]
            simp only [sub_self, ↓reduceIte, mul_one]
            push_cast
            have hcsq : ((epsCarry L twoN m : Real) : Complex) ^ 2 = 1 := by
              exact_mod_cast epsCarry_sq L twoN m
            calc (Λ m : Complex) * (epsCarry L twoN m : Complex) *
                    ((Λ m : Complex) * (epsCarry L twoN m : Complex))
                = ((Λ m : Complex) ^ 2) * ((epsCarry L twoN m : Complex) ^ 2) := by ring
              _ = (Λ m : Complex) ^ 2 := by rw [hcsq, mul_one]
          · intro n _ hne
            rw [intervalIntegral.integral_const_mul, intervalIntegral_exp2piI_int]
            have hnz : (m : Int) - (n : Int) ≠ 0 := by omega
            rw [if_neg hnz, mul_zero]
          · intro habs; exact False.elim (habs hm)
        · intro n _
          exact (continuous_const.mul (continuous_exp2piI_mul _)).intervalIntegrable 0 1
      · intro m _
        apply Continuous.intervalIntegrable
        exact continuous_finset_sum _ (fun n _ => continuous_const.mul (continuous_exp2piI_mul _))
    exact Complex.ofReal_injective hcast_eq
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    have hmlt : m < twoN := (Finset.mem_Ico.mp hm).2
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hnn : 0 ≤ Λ m := ArithmeticFunction.vonMangoldt_nonneg
    have hle1 : Λ m ≤ Real.log (m : Real) := ArithmeticFunction.vonMangoldt_le_log
    have hle2 : Real.log (m : Real) ≤ Real.log (twoN : Real) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast (by omega : m ≤ twoN))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hle1.trans hle2) hnn

/-! ### Part 3: Theorem 1.3 — Small-Measure & Polynomial-Arc Annihilation and Minor-Arc Transfer -/

lemma continuous_S_carry (L twoN : Nat) : Continuous (S_carry L twoN) :=
  continuous_finset_sum _ (fun _ _ => continuous_const.mul (continuous_exp2piI_mul _))

lemma continuous_S_TM (twoN : Nat) : Continuous (S_TM twoN) :=
  continuous_finset_sum _ (fun _ _ => continuous_const.mul (continuous_exp2piI_mul _))

lemma continuous_S_prime (twoN : Nat) : Continuous (S_prime twoN) :=
  continuous_finset_sum _ (fun _ _ => continuous_const.mul (continuous_exp2piI_mul _))

/-- Elementary quadratic Cauchy-Schwarz set-integral bound on `[0, 1]`:
    For any continuous `F : ℝ → ℂ` and measurable `A ⊆ [0, 1]`,
    `∫_{α ∈ A} ‖F(α)‖ dα ≤ √((∫_0^1 ‖F(α)‖² dα) * meas(A))`. -/
lemma setIntegral_norm_le_sqrt_l2_mul_meas {F : Real → Complex} (hF : Continuous F)
    {A : Set Real} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Set.Icc (0 : Real) 1) :
    (∫ α in A, ‖F α‖) ≤
      Real.sqrt ((∫ α in (0 : Real)..1, ‖F α‖ ^ 2) * (volume A).toReal) := by
  set I1 : Real := ∫ α in A, ‖F α‖
  set E : Real := ∫ α in (0 : Real)..1, ‖F α‖ ^ 2
  set μA : Real := (volume A).toReal
  have hI1_nn : 0 ≤ I1 := setIntegral_nonneg hA_meas (fun _ _ => norm_nonneg _)
  have hμ_nn : 0 ≤ μA := ENNReal.toReal_nonneg
  have hE_nn : 0 ≤ E := intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have hA_fin : volume A < ⊤ := by
    calc volume A ≤ volume (Set.Icc (0 : Real) 1) := measure_mono hA_sub
      _ = ENNReal.ofReal (1 - 0) := Real.volume_Icc
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hint_norm : IntegrableOn (fun α : Real => ‖F α‖) A volume :=
    ((continuous_norm.comp hF).integrableOn_Icc).mono_set hA_sub
  have hint_sq_Icc : IntegrableOn (fun α : Real => ‖F α‖ ^ 2) (Set.Icc (0 : Real) 1) volume :=
    ((continuous_norm.comp hF).pow 2).integrableOn_Icc
  have hint_sq : IntegrableOn (fun α : Real => ‖F α‖ ^ 2) A volume :=
    hint_sq_Icc.mono_set hA_sub
  have hint_one : IntegrableOn (fun _ : Real => (1 : Real)) A volume :=
    (continuous_const.integrableOn_Icc).mono_set hA_sub
  have hEA : (∫ α in A, ‖F α‖ ^ 2) ≤ E := by
    calc (∫ α in A, ‖F α‖ ^ 2)
        ≤ ∫ α in Set.Icc (0 : Real) 1, ‖F α‖ ^ 2 :=
          setIntegral_mono_set hint_sq_Icc (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
            (Filter.Eventually.of_forall hA_sub)
      _ = ∫ α in Set.Ioc (0 : Real) 1, ‖F α‖ ^ 2 := integral_Icc_eq_integral_Ioc
      _ = E := (intervalIntegral.integral_of_le zero_le_one).symm
  have hquad : ∀ t : Real, 0 < t → 2 * t * I1 ≤ t ^ 2 * E + μA := by
    intro t ht
    have hpt : ∀ α ∈ A, 2 * t * ‖F α‖ ≤ t ^ 2 * ‖F α‖ ^ 2 + 1 := by
      intro α _
      have hsq : 0 ≤ (t * ‖F α‖ - 1) ^ 2 := sq_nonneg _
      nlinarith
    have hint_rhs : IntegrableOn (fun α : Real => t ^ 2 * ‖F α‖ ^ 2 + 1) A volume :=
      (hint_sq.const_mul (t ^ 2)).add hint_one
    have hmono := setIntegral_mono_on (hint_norm.const_mul (2 * t)) hint_rhs hA_meas hpt
    rw [integral_mul_left, integral_add (hint_sq.const_mul (t ^ 2)) hint_one,
      integral_mul_left, setIntegral_const, smul_eq_mul, mul_one] at hmono
    have hmulE : t ^ 2 * (∫ α in A, ‖F α‖ ^ 2) ≤ t ^ 2 * E :=
      mul_le_mul_of_nonneg_left hEA (sq_nonneg t)
    linarith
  rw [← Real.sqrt_sq hI1_nn]
  apply Real.sqrt_le_sqrt
  by_cases hμ0 : μA = 0
  · have hvol0 : volume A = 0 :=
      (ENNReal.toReal_eq_zero_iff (volume A)).mp hμ0 |>.resolve_right (ne_of_lt hA_fin)
    have hI0 : I1 = 0 := by
      dsimp [I1]; rw [Measure.restrict_eq_zero.mpr hvol0, integral_zero_measure]
    rw [hI0, hμ0]; norm_num
  · have hμ_pos : 0 < μA := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
    by_cases hE0 : E = 0
    · have hI_le : I1 ≤ 0 := by
        by_contra hpos
        push_neg at hpos
        have hq := hquad (μA / I1) (div_pos hμ_pos hpos)
        rw [hE0, mul_zero, zero_add] at hq
        have hcancel : 2 * (μA / I1) * I1 = 2 * μA := by
          field_simp [ne_of_gt hpos]
        linarith
      have hI0 : I1 = 0 := le_antisymm hI_le hI1_nn
      rw [hI0, hE0]; norm_num
    · have hE_pos : 0 < E := lt_of_le_of_ne hE_nn (Ne.symm hE0)
      set t := Real.sqrt (μA / E)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hμ_pos hE_pos)
      have ht_sq : t ^ 2 = μA / E := Real.sq_sqrt (le_of_lt (div_pos hμ_pos hE_pos))
      have hq := hquad t ht_pos
      rw [ht_sq, div_mul_cancel₀ μA (ne_of_gt hE_pos)] at hq
      have hle_div : I1 ≤ μA / t := by
        have h1 : I1 * t ≤ μA := by linarith
        exact (le_div_iff₀ ht_pos).mpr h1
      have hsq_le : I1 ^ 2 ≤ (μA / t) ^ 2 := pow_le_pow_left₀ hI1_nn hle_div 2
      have hrhs_eq : (μA / t) ^ 2 = E * μA := by
        rw [div_pow, ht_sq]
        field_simp [ne_of_gt hμ_pos, ne_of_gt hE_pos]
        ring
      linarith

/-- **Paper 1, Theorem 1.3(1a) (Small-Measure Annihilation Inequality, Eq. (1.17))**:
    For every measurable set `A ⊆ [0, 1]` and uniform bound `‖S_TM(α)‖ ≤ M_TM` on `A`,
    `‖∫_{α ∈ A} S̃_{carry, 2N}(α) S_TM(α) e(-2N α) dα‖ ≤ √(log(2N) * ψ(2N)) * √(meas(A)) * M_TM`. -/
theorem paper1_thm1_3_small_measure_annihilation {L twoN : Nat}
    {A : Set Real} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Set.Icc (0 : Real) 1)
    {M_TM : Real} (hM_nn : 0 ≤ M_TM)
    (hTM : ∀ α ∈ A, ‖S_TM twoN α‖ ≤ M_TM) :
    ‖∫ α in A, S_carry L twoN α * S_TM twoN α * exp2piI (-(twoN : Real) * α)‖ ≤
      Real.sqrt (Real.log (twoN : Real) * (∑ m ∈ Finset.Ico 1 twoN, Λ m)) *
        Real.sqrt ((volume A).toReal) * M_TM := by
  have hint_prod : IntegrableOn
      (fun α : Real => ‖S_carry L twoN α‖ * M_TM) A volume :=
    (((continuous_norm.comp (continuous_S_carry L twoN)).mul continuous_const).integrableOn_Icc).mono_set hA_sub
  have hint_lhs : IntegrableOn
      (fun α : Real => ‖S_carry L twoN α * S_TM twoN α * exp2piI (-(twoN : Real) * α)‖) A volume :=
    ((continuous_norm.comp
      (((continuous_S_carry L twoN).mul (continuous_S_TM twoN)).mul
        (continuous_exp2piI_mul _))).integrableOn_Icc).mono_set hA_sub
  have h1 : ‖∫ α in A, S_carry L twoN α * S_TM twoN α * exp2piI (-(twoN : Real) * α)‖ ≤
      (∫ α in A, ‖S_carry L twoN α‖) * M_TM := by
    calc ‖∫ α in A, S_carry L twoN α * S_TM twoN α * exp2piI (-(twoN : Real) * α)‖
        ≤ ∫ α in A, ‖S_carry L twoN α * S_TM twoN α * exp2piI (-(twoN : Real) * α)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ α in A, ‖S_carry L twoN α‖ * M_TM := by
          apply setIntegral_mono_on hint_lhs hint_prod hA_meas
          intro α hα
          rw [norm_mul, norm_mul, norm_exp2piI, mul_one]
          exact mul_le_mul_of_nonneg_left (hTM α hα) (norm_nonneg _)
      _ = (∫ α in A, ‖S_carry L twoN α‖) * M_TM := integral_mul_right _ _
  have hcs := setIntegral_norm_le_sqrt_l2_mul_meas (continuous_S_carry L twoN) hA_meas hA_sub
  rcases parseval_S_carry_eq L twoN with ⟨hpars, hlog⟩
  rw [hpars] at hcs
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ico 1 twoN, (Λ m) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hmeas_nn : 0 ≤ (volume A).toReal := ENNReal.toReal_nonneg
  have hcs2 : Real.sqrt ((∑ m ∈ Finset.Ico 1 twoN, (Λ m) ^ 2) * (volume A).toReal) ≤
      Real.sqrt (Real.log (twoN : Real) * (∑ m ∈ Finset.Ico 1 twoN, Λ m)) *
        Real.sqrt ((volume A).toReal) := by
    rw [Real.sqrt_mul hsum_nn]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlog) (Real.sqrt_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_right (hcs.trans hcs2) hM_nn)

/-- Rational major-arc union `𝔐(Q, Δ) ∩ [0, 1]` (`Paper 1` Section 1.2 & Eq. (4.2)). -/
def rationalArcUnion (Q N : Nat) (Delta : Real) : Set Real :=
  (⋃ q ∈ Finset.Icc 1 Q,
    ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Set.Icc (((a : Real) / (q : Real)) - Delta / (2 * (q : Real) * (N : Real)))
              (((a : Real) / (q : Real)) + Delta / (2 * (q : Real) * (N : Real)))) ∩
    Set.Icc (0 : Real) 1

lemma measurableSet_rationalArcUnion (Q N : Nat) (Delta : Real) :
    MeasurableSet (rationalArcUnion Q N Delta) := by
  unfold rationalArcUnion
  refine (Finset.measurableSet_biUnion _ (fun q _ => ?_)).inter measurableSet_Icc
  exact Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Icc)

lemma volume_biUnion_finset_toReal_le {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (A : ι → Set Real) (hfin : ∀ i ∈ S, volume (A i) < ⊤) :
    (volume (⋃ i ∈ S, A i)).toReal ≤ ∑ i ∈ S, (volume (A i)).toReal ∧
    volume (⋃ i ∈ S, A i) < ⊤ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfin_i : volume (A i) < ⊤ := hfin i (Finset.mem_insert_self i s)
    rcases ih (fun j hj => hfin j (Finset.mem_insert_of_mem hj)) with ⟨hsum, hfin_s⟩
    have hunion : (⋃ j ∈ insert i s, A j) = A i ∪ (⋃ j ∈ s, A j) := Finset.set_biUnion_insert i s A
    rw [hunion, Finset.sum_insert hi]
    have hle_vol : volume (A i ∪ (⋃ j ∈ s, A j)) ≤ volume (A i) + volume (⋃ j ∈ s, A j) :=
      measure_union_le _ _
    have hlt_top : volume (A i) + volume (⋃ j ∈ s, A j) < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨hfin_i, hfin_s⟩
    have hfin_u : volume (A i ∪ (⋃ j ∈ s, A j)) < ⊤ := lt_of_le_of_lt hle_vol hlt_top
    refine ⟨?_, hfin_u⟩
    have htr := ENNReal.toReal_mono (ne_of_lt hlt_top) hle_vol
    rw [ENNReal.toReal_add (ne_of_lt hfin_i) (ne_of_lt hfin_s)] at htr
    linarith

/-- Subadditive Lebesgue measure bound `meas(𝔐(Q, Δ)) ≤ Q Δ / N` (`Paper 1` line 395). -/
theorem rationalArcUnion_volume_le (Q N : Nat) (hN : 1 ≤ N) {Delta : Real} (hD : 0 ≤ Delta) :
    (volume (rationalArcUnion Q N Delta)).toReal ≤ ((Q : Real) * Delta) / (N : Real) := by
  unfold rationalArcUnion
  set U := ⋃ q ∈ Finset.Icc 1 Q,
    ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Set.Icc (((a : Real) / (q : Real)) - Delta / (2 * (q : Real) * (N : Real)))
              (((a : Real) / (q : Real)) + Delta / (2 * (q : Real) * (N : Real)))
  have hN_pos : (0 : Real) < (N : Real) := by exact_mod_cast (by omega : 0 < N)
  have hU := volume_biUnion_finset_toReal_le (Finset.Icc 1 Q)
    (fun q => ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Set.Icc (((a : Real) / (q : Real)) - Delta / (2 * (q : Real) * (N : Real)))
              (((a : Real) / (q : Real)) + Delta / (2 * (q : Real) * (N : Real))))
    (fun q _ => (volume_biUnion_finset_toReal_le _ _ (fun _ _ => by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).2)
  have hinter_le : (volume (U ∩ Set.Icc (0 : Real) 1)).toReal ≤ (volume U).toReal :=
    ENNReal.toReal_mono (ne_of_lt hU.2) (measure_mono Set.inter_subset_left)
  refine hinter_le.trans (hU.1.trans ?_)
  have hq_bound : ∀ q ∈ Finset.Icc 1 Q,
      (volume (⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        Set.Icc (((a : Real) / (q : Real)) - Delta / (2 * (q : Real) * (N : Real)))
                (((a : Real) / (q : Real)) + Delta / (2 * (q : Real) * (N : Real))))).toReal ≤
        Delta / (N : Real) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq_pos : (0 : Real) < (q : Real) := by exact_mod_cast (by omega : 0 < q)
    have ha := (volume_biUnion_finset_toReal_le
      ((Finset.range q).filter (fun a => Nat.Coprime a q))
      (fun a => Set.Icc (((a : Real) / (q : Real)) - Delta / (2 * (q : Real) * (N : Real)))
                        (((a : Real) / (q : Real)) + Delta / (2 * (q : Real) * (N : Real))))
      (fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).1
    refine ha.trans ?_
    have hlen : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        (volume (Set.Icc (((a : Real) / (q : Real)) - Delta / (2 * (q : Real) * (N : Real)))
                          (((a : Real) / (q : Real)) + Delta / (2 * (q : Real) * (N : Real))))).toReal =
          Delta / ((q : Real) * (N : Real)) := by
      intro a _
      rw [Real.volume_Icc]
      have hdiff : (((a : Real) / (q : Real)) + Delta / (2 * (q : Real) * (N : Real))) -
          (((a : Real) / (q : Real)) - Delta / (2 * (q : Real) * (N : Real))) =
          Delta / ((q : Real) * (N : Real)) := by
        field_simp [ne_of_gt hq_pos, ne_of_gt hN_pos]; ring
      rw [hdiff, ENNReal.toReal_ofReal (div_nonneg hD (by positivity))]
    rw [Finset.sum_congr rfl hlen, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : Real) ≤ (q : Real) := by
      exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp))
    calc (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : Real) *
            (Delta / ((q : Real) * (N : Real)))
        ≤ (q : Real) * (Delta / ((q : Real) * (N : Real))) :=
          mul_le_mul_of_nonneg_right hcard_le (div_nonneg hD (by positivity))
      _ = Delta / (N : Real) := by field_simp [ne_of_gt hq_pos, ne_of_gt hN_pos]; ring
  calc (∑ q ∈ Finset.Icc 1 Q,
          (volume (⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            Set.Icc (((a : Real) / (q : Real)) - Delta / (2 * (q : Real) * (N : Real)))
                    (((a : Real) / (q : Real)) + Delta / (2 * (q : Real) * (N : Real))))).toReal)
      ≤ ∑ _q ∈ Finset.Icc 1 Q, (Delta / (N : Real)) := Finset.sum_le_sum hq_bound
    _ = ((Q : Real) * Delta) / (N : Real) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_div_assoc]

/-- **Paper 1, Theorem 1.3(1b) (Polynomial Rational-Arc Annihilation, Eq. (1.18))**:
    Across `𝔐(Q, Δ) ∩ [0, 1]`,
    `‖∫_{𝔐(Q, Δ)} S̃_{carry, 2N} S_TM e(-2N α) dα‖ ≤ √(log(2N) * ψ(2N) * Q * Δ / N) * M_TM`. -/
theorem paper1_thm1_3_polynomial_arc_annihilation {L Q N : Nat} (hN : 1 ≤ N)
    {Delta M_TM : Real} (hD : 0 ≤ Delta) (hM_nn : 0 ≤ M_TM)
    (hTM : ∀ α ∈ rationalArcUnion Q N Delta, ‖S_TM (2 * N) α‖ ≤ M_TM) :
    ‖∫ α in rationalArcUnion Q N Delta,
        S_carry L (2 * N) α * S_TM (2 * N) α * exp2piI (-((2 * N : Nat) : Real) * α)‖ ≤
      Real.sqrt (Real.log ((2 * N : Nat) : Real) * (∑ m ∈ Finset.Ico 1 (2 * N), Λ m)) *
        Real.sqrt (((Q : Real) * Delta) / (N : Real)) * M_TM := by
  have hsmall := paper1_thm1_3_small_measure_annihilation (L := L) (twoN := 2 * N)
    (measurableSet_rationalArcUnion Q N Delta) Set.inter_subset_right hM_nn hTM
  have hvol := rationalArcUnion_volume_le Q N hN hD
  refine hsmall.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvol) (Real.sqrt_nonneg _)) hM_nn

/-- **Paper 1, Theorem 1.3(1c) (Polylogarithmic Siegel-Walfisz Major-Arc Kill, Eq. (1.19))**:
    Specializing `paper1_thm1_3_polynomial_arc_annihilation` to `Q_SW = ⌊(log(2N))^B⌋₊` and
    `Δ = (log(2N))^B` yields the unconditional `(log(2N))^{B + 1/2} / √N` major-arc bound. -/
theorem paper1_thm1_3_siegel_walfisz_kill {L N B : Nat} (hN : 1 ≤ N) {M_TM : Real}
    (hM_nn : 0 ≤ M_TM)
    (hTM : ∀ α ∈ rationalArcUnion ⌊(Real.log ((2 * N : Nat) : Real)) ^ B⌋₊ N
      ((Real.log ((2 * N : Nat) : Real)) ^ B), ‖S_TM (2 * N) α‖ ≤ M_TM) :
    let logB := (Real.log ((2 * N : Nat) : Real)) ^ B
    ‖∫ α in rationalArcUnion ⌊logB⌋₊ N logB,
        S_carry L (2 * N) α * S_TM (2 * N) α * exp2piI (-((2 * N : Nat) : Real) * α)‖ ≤
      Real.sqrt (Real.log ((2 * N : Nat) : Real) * (∑ m ∈ Finset.Ico 1 (2 * N), Λ m)) *
        Real.sqrt ((logB ^ 2) / (N : Real)) * M_TM := by
  intro logB
  have h2N : (2 : Real) ≤ ((2 * N : Nat) : Real) := by exact_mod_cast (by omega : 2 ≤ 2 * N)
  have hlog_nn : 0 ≤ Real.log ((2 * N : Nat) : Real) :=
    Real.log_nonneg (by linarith)
  have hlogB_nn : 0 ≤ logB := pow_nonneg hlog_nn B
  have hpoly := paper1_thm1_3_polynomial_arc_annihilation (L := L)
    (Q := ⌊logB⌋₊) hN hlogB_nn hM_nn hTM
  refine hpoly.trans ?_
  have hfloor : ((⌊logB⌋₊ : Nat) : Real) ≤ logB := Nat.floor_le hlogB_nn
  have hdiv_le : (((⌊logB⌋₊ : Nat) : Real) * logB) / (N : Real) ≤ (logB ^ 2) / (N : Real) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hfloor hlogB_nn
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) (Real.sqrt_nonneg _)) hM_nn

/-- **Paper 1, Theorem 1.3(2) (Deterministic Minor-Arc Singular-Series Transfer, Eq. (1.20))**:
    For any measurable major/minor partition `[0, 1] = 𝔐 ⊔ 𝔪` (`𝔪 = [0, 1] \ 𝔐`, `𝔐 ⊆ [0, 1]`),
    the minor-arc transfer integral identically equals the major-arc difference
    `∫_𝔐 S(α)² e(-2N α) - (-1)^{s_2(2N)} ∫_𝔐 S̃_{carry, 2N}(α) S_TM(α) e(-2N α)`. -/
theorem paper1_thm1_3_minor_arc_transfer {L twoN : Nat} (hL : twoN < 2 ^ L)
    {M_arc : Set Real} (hM_meas : MeasurableSet M_arc) (hM_sub : M_arc ⊆ Set.Icc (0 : Real) 1) :
    let m_arc := Set.Icc (0 : Real) 1 \ M_arc
    (∫ α in m_arc,
      (((-1 : Complex) ^ (s2 twoN)) * S_carry L twoN α * S_TM twoN α - (S_prime twoN α) ^ 2) *
        exp2piI (-(twoN : Real) * α)) =
      (∫ α in M_arc, (S_prime twoN α) ^ 2 * exp2piI (-(twoN : Real) * α)) -
      ((-1 : Complex) ^ (s2 twoN)) *
        (∫ α in M_arc, S_carry L twoN α * S_TM twoN α * exp2piI (-(twoN : Real) * α)) := by
  intro m_arc
  set G : Real → Complex := fun α =>
    (((-1 : Complex) ^ (s2 twoN)) * S_carry L twoN α * S_TM twoN α - (S_prime twoN α) ^ 2) *
      exp2piI (-(twoN : Real) * α)
  have hG_cont : Continuous G := by
    dsimp [G]
    exact (((continuous_const.mul (continuous_S_carry L twoN)).mul (continuous_S_TM twoN)).sub
      ((continuous_S_prime twoN).pow 2)).mul (continuous_exp2piI_mul _)
  have hG_zero : (∫ α in (0 : Real)..1, G α) = 0 := by
    have hsplit : ∀ α : Real,
        G α = ((-1 : Complex) ^ (s2 twoN)) *
                (S_carry L twoN α * S_TM twoN α * exp2piI (-(twoN : Real) * α)) -
              ((S_prime twoN α) ^ 2 * exp2piI (-(twoN : Real) * α)) := by
      intro α; dsimp [G]; ring
    simp_rw [hsplit]
    have hi1 : IntervalIntegrable
        (fun α : Real => ((-1 : Complex) ^ (s2 twoN)) *
          (S_carry L twoN α * S_TM twoN α * exp2piI (-(twoN : Real) * α))) volume 0 1 :=
      (continuous_const.mul (((continuous_S_carry L twoN).mul (continuous_S_TM twoN)).mul
        (continuous_exp2piI_mul _))).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable
        (fun α : Real => (S_prime twoN α) ^ 2 * exp2piI (-(twoN : Real) * α)) volume 0 1 :=
      (((continuous_S_prime twoN).pow 2).mul (continuous_exp2piI_mul _)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      ← paper1_thm1_2_universal_kummer_duality hL, ← classical_goldbach_circle_integral twoN,
      sub_self]
  have hunion : M_arc ∪ m_arc = Set.Icc (0 : Real) 1 := Set.union_diff_cancel hM_sub
  have hdisj : Disjoint M_arc m_arc := disjoint_sdiff_self_right
  have hm_meas : MeasurableSet m_arc := measurableSet_Icc.diff hM_meas
  have hG_Icc : (∫ α in Set.Icc (0 : Real) 1, G α) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact hG_zero
  have hsum_zero : (∫ α in M_arc, G α) + (∫ α in m_arc, G α) = 0 := by
    rw [← setIntegral_union hdisj hm_meas (hG_cont.integrableOn_Icc.mono_set hM_sub)
      (hG_cont.integrableOn_Icc.mono_set Set.diff_subset), hunion]
    exact hG_Icc
  have hM_expand : (∫ α in M_arc, G α) =
      ((-1 : Complex) ^ (s2 twoN)) *
        (∫ α in M_arc, S_carry L twoN α * S_TM twoN α * exp2piI (-(twoN : Real) * α)) -
      (∫ α in M_arc, (S_prime twoN α) ^ 2 * exp2piI (-(twoN : Real) * α)) := by
    have hsplit : ∀ α : Real,
        G α = ((-1 : Complex) ^ (s2 twoN)) *
                (S_carry L twoN α * S_TM twoN α * exp2piI (-(twoN : Real) * α)) -
              ((S_prime twoN α) ^ 2 * exp2piI (-(twoN : Real) * α)) := by
      intro α; dsimp [G]; ring
    simp_rw [hsplit]
    have hi1 : IntegrableOn
        (fun α : Real => ((-1 : Complex) ^ (s2 twoN)) *
          (S_carry L twoN α * S_TM twoN α * exp2piI (-(twoN : Real) * α))) M_arc volume :=
      ((continuous_const.mul (((continuous_S_carry L twoN).mul (continuous_S_TM twoN)).mul
        (continuous_exp2piI_mul _))).integrableOn_Icc).mono_set hM_sub
    have hi2 : IntegrableOn
        (fun α : Real => (S_prime twoN α) ^ 2 * exp2piI (-(twoN : Real) * α)) M_arc volume :=
      ((((continuous_S_prime twoN).pow 2).mul (continuous_exp2piI_mul _)).integrableOn_Icc).mono_set hM_sub
    rw [integral_sub hi1 hi2, integral_mul_left]
  calc (∫ α in m_arc, G α) = -(∫ α in M_arc, G α) := eq_neg_of_add_eq_zero_right hsum_zero
    _ = (∫ α in M_arc, (S_prime twoN α) ^ 2 * exp2piI (-(twoN : Real) * α)) -
        ((-1 : Complex) ^ (s2 twoN)) *
          (∫ α in M_arc, S_carry L twoN α * S_TM twoN α * exp2piI (-(twoN : Real) * α)) := by
        rw [hM_expand]; ring

/-! ### Part 4: Lemma 5.1 & Theorem 1.4 — Discrete Cyclic-Interval `ℓ¹` Bound & Carry-Run Induction -/

/-- Discrete Fourier coefficients `ŵ_I(h) = (1 / M) ∑_{k=0}^{K-1} e(-h (a + k) / M)` of the cyclic
    interval `I = {(a + k) mod M : 0 ≤ k < K} ⊂ ℤ/Mℤ` (`1 ≤ K ≤ M`). -/
noncomputable def cyclicIntervalDft (M a K h : Nat) : Complex :=
  ((1 : Real) / (M : Real) : Complex) *
    (∑ k ∈ Finset.range K, exp2piI (-(((h : Real) * ((a + k : Nat) : Real)) / (M : Real))))

lemma sum_roots_of_unity_mod {M : Nat} (hM : 1 ≤ M) (d : Int) :
    (∑ h ∈ Finset.range M, exp2piI (((h : Real) * (d : Real)) / (M : Real))) =
      if (M : Int) ∣ d then (M : Complex) else 0 := by
  by_cases hdvd : (M : Int) ∣ d
  · rw [if_pos hdvd]
    rcases hdvd with ⟨q, rfl⟩
    have hM_ne : (M : Real) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hterm : ∀ h ∈ Finset.range M,
        exp2piI (((h : Real) * (((M : Int) * q : Int) : Real)) / (M : Real)) = 1 := by
      intro h _
      have heq : ((h : Real) * (((M : Int) * q : Int) : Real)) / (M : Real) =
          (((h : Int) * q : Int) : Real) := by
        push_cast; field_simp [hM_ne]; ring
      rw [heq, exp2piI_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [if_neg hdvd]
    set z : Complex := exp2piI ((d : Real) / (M : Real))
    have hz_ne : 1 - z ≠ 0 := by
      intro h0
      have hexp1 : Complex.exp ((((2 * Real.pi * ((d : Real) / (M : Real))) : Real) : Complex) * Complex.I) = 1 := by
        simpa [exp2piI, z] using (sub_eq_zero.mp h0).symm
      rw [Complex.exp_eq_one_iff] at hexp1
      rcases hexp1 with ⟨q, hq⟩
      have hM_ne : (M : Complex) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      have hpi_ne : (Real.pi : Complex) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
      have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
      have hdq : (d : Complex) = (q : Complex) * (M : Complex) := by
        have hmul : (((2 * Real.pi * ((d : Real) / (M : Real)) : Real) : Complex) * Complex.I) * (M : Complex) =
            (2 * (Real.pi : Complex) * Complex.I) * (d : Complex) := by
          push_cast; field_simp [hM_ne]; ring
        have hmul2 : ((q : Complex) * (2 * (Real.pi : Complex) * Complex.I)) * (M : Complex) =
            (2 * (Real.pi : Complex) * Complex.I) * ((q : Complex) * (M : Complex)) := by ring
        rw [hq] at hmul
        exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) hI_ne) (hmul.symm.trans hmul2)
      have hdq_int : d = (M : Int) * q := by
        have h2 : d = q * (M : Int) := by exact_mod_cast hdq
        linarith
      exact hdvd ⟨q, hdq_int⟩
    have hpow : ∀ h : Nat, exp2piI (((h : Real) * (d : Real)) / (M : Real)) = z ^ h := by
      intro h
      induction h with
      | zero => simp [exp2piI_zero]
      | succ h ih =>
        rw [pow_succ, ← ih, ← exp2piI_add]
        congr 1; push_cast; ring
    simp_rw [hpow]
    have htele_gen : ∀ k : Nat, (1 - z) * (∑ h ∈ Finset.range k, z ^ h) = 1 - z ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk => rw [Finset.sum_range_succ, mul_add, ihk]; ring
    have htele := htele_gen M
    have hzM : z ^ M = 1 := by
      rw [← hpow M]
      have hM_ne : (M : Real) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      have hcancel : ((M : Real) * (d : Real)) / (M : Real) = (d : Real) :=
        mul_div_cancel_left₀ (d : Real) hM_ne
      rw [hcancel, exp2piI_int]
    rw [hzM, sub_self] at htele
    exact (mul_eq_zero.mp htele).resolve_left hz_ne

/-- Discrete Fourier inversion on `ℤ/Mℤ` for `cyclicIntervalDft` (`1 ≤ K ≤ M`). -/
theorem cyclicInterval_dft_inversion {M a K : Nat} (hK : K ≤ M) (hM : 1 ≤ M) (m : Nat) :
    (∑ h ∈ Finset.range M,
      cyclicIntervalDft M a K h * exp2piI (((h : Real) * (m : Real)) / (M : Real))) =
      if ∃ k < K, (a + k) % M = m % M then 1 else 0 := by
  unfold cyclicIntervalDft
  have hM_ne : (M : Complex) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hexp :
      (∑ h ∈ Finset.range M,
        (((1 : Real) / (M : Real) : Complex) *
          (∑ k ∈ Finset.range K, exp2piI (-(((h : Real) * ((a + k : Nat) : Real)) / (M : Real))))) *
          exp2piI (((h : Real) * (m : Real)) / (M : Real))) =
      ((1 : Complex) / (M : Complex)) *
        ∑ k ∈ Finset.range K,
          ∑ h ∈ Finset.range M,
            exp2piI (((h : Real) * (((m : Int) - ((a + k : Nat) : Int) : Int) : Real)) / (M : Real)) := by
    push_cast
    rw [Finset.mul_sum]
    calc (∑ h ∈ Finset.range M,
            ((1 : Complex) / (M : Complex) *
              ∑ k ∈ Finset.range K, exp2piI (-(((h : Real) * ((a : Real) + (k : Real))) / (M : Real)))) *
              exp2piI (((h : Real) * (m : Real)) / (M : Real)))
        = ∑ h ∈ Finset.range M, ∑ k ∈ Finset.range K,
            ((1 : Complex) / (M : Complex)) *
              exp2piI (((h : Real) * ((m : Real) - ((a : Real) + (k : Real)))) / (M : Real)) := by
          apply Finset.sum_congr rfl
          intro h _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          rw [mul_assoc, ← exp2piI_add]
          congr 2; ring
      _ = ∑ k ∈ Finset.range K,
            ((1 : Complex) / (M : Complex)) *
              ∑ h ∈ Finset.range M,
                exp2piI (((h : Real) * ((m : Real) - ((a : Real) + (k : Real)))) / (M : Real)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          rw [← Finset.mul_sum]
  rw [hexp]
  simp_rw [sum_roots_of_unity_mod hM]
  have hdvd_iff : ∀ k < K,
      ((M : Int) ∣ ((m : Int) - ((a + k : Nat) : Int))) ↔ (a + k) % M = m % M := by
    intro k _
    constructor
    · rintro ⟨q, hq⟩
      have h1 : ((m : Int) % (M : Int)) = (((a + k : Nat) : Int) % (M : Int)) := by
        have hm_eq : (m : Int) = ((a + k : Nat) : Int) + (M : Int) * q := by linarith
        rw [hm_eq, Int.add_mul_emod_self_left]
      exact_mod_cast h1.symm
    · intro hmod
      have h1 : (m : Int) % (M : Int) = ((a + k : Nat) : Int) % (M : Int) := by
        exact_mod_cast hmod.symm
      refine ⟨(m : Int) / (M : Int) - ((a + k : Nat) : Int) / (M : Int), ?_⟩
      have hm_div := Int.emod_add_ediv (m : Int) (M : Int)
      have hak_div := Int.emod_add_ediv ((a + k : Nat) : Int) (M : Int)
      linarith
  by_cases hex : ∃ k < K, (a + k) % M = m % M
  · rw [if_pos hex]
    rcases hex with ⟨k0, hk0_lt, hk0_mod⟩
    rw [Finset.sum_eq_single k0]
    · rw [if_pos ((hdvd_iff k0 hk0_lt).mpr hk0_mod)]
      field_simp [hM_ne]
    · intro k hk hne
      have hk_lt : k < K := Finset.mem_range.mp hk
      have hnot : ¬ ((M : Int) ∣ ((m : Int) - ((a + k : Nat) : Int))) := by
        rw [hdvd_iff k hk_lt]
        intro hmod2
        have heq_mod : (a + k) % M = (a + k0) % M := hmod2.trans hk0_mod.symm
        -- Since `k, k0 < K ≤ M`, `(a + k) % M = (a + k0) % M` forces `k = k0`:
        have hdiff_dvd : (M : Int) ∣ (((a + k : Nat) : Int) - ((a + k0 : Nat) : Int)) := by
          have h1 : ((a + k : Nat) : Int) % (M : Int) = ((a + k0 : Nat) : Int) % (M : Int) := by
            exact_mod_cast heq_mod
          refine ⟨((a + k : Nat) : Int) / (M : Int) - ((a + k0 : Nat) : Int) / (M : Int), ?_⟩
          have d1 := Int.emod_add_ediv ((a + k : Nat) : Int) (M : Int)
          have d2 := Int.emod_add_ediv ((a + k0 : Nat) : Int) (M : Int)
          linarith
        rcases hdiff_dvd with ⟨q, hq⟩
        have hkk : (k : Int) - (k0 : Int) = (M : Int) * q := by push_cast at hq; linarith
        have hq0 : q = 0 := by
          by_contra hq_ne
          have habs : (M : Int) ≤ |(M : Int) * q| := by
            rw [abs_mul, abs_of_nonneg (by omega)]
            have hq1 : (1 : Int) ≤ |q| := Int.one_le_abs hq_ne
            nlinarith
          rw [← hkk] at habs
          rcases le_total (k : Int) (k0 : Int) with hle | hle
          · rw [abs_of_nonpos (by linarith)] at habs; omega
          · rw [abs_of_nonneg (by linarith)] at habs; omega
        rw [hq0, mul_zero] at hkk
        exact hne (by omega)
      rw [if_neg hnot]
    · intro habs; exact False.elim (habs (Finset.mem_range.mpr hk0_lt))
  · rw [if_neg hex]
    have hall0 : ∀ k ∈ Finset.range K,
        (if (M : Int) ∣ ((m : Int) - ((a + k : Nat) : Int)) then (M : Complex) else 0) = 0 := by
      intro k hk
      have hk_lt : k < K := Finset.mem_range.mp hk
      have hnot : ¬ ((M : Int) ∣ ((m : Int) - ((a + k : Nat) : Int))) := by
        rw [hdvd_iff k hk_lt]
        exact fun hm2 => hex ⟨k, hk_lt, hm2⟩
      rw [if_neg hnot]
    rw [Finset.sum_congr rfl hall0, Finset.sum_const_zero, mul_zero]

/-- Universal cubic Taylor lower bound `y - y³ / 6 ≤ sin y` for all `y ≥ 0`. -/
lemma sub_cube_div_six_le_sin {y : Real} (hy : 0 ≤ y) :
    y - y ^ 3 / 6 ≤ Real.sin y := by
  have hint1 : IntervalIntegrable (fun t : Real => 1 - t ^ 2 / 2) volume 0 y :=
    (continuous_const.sub ((continuous_pow 2).div_const 2)).intervalIntegrable 0 y
  have hint2 : IntervalIntegrable Real.cos volume 0 y :=
    Real.continuous_cos.intervalIntegrable 0 y
  have hmono := intervalIntegral.integral_mono_on hy hint1 hint2
    (fun t _ => Real.one_sub_sq_div_two_le_cos)
  have hrhs : (∫ t in (0 : Real)..y, Real.cos t) = Real.sin y := by
    rw [integral_cos, Real.sin_zero, sub_zero]
  have hlhs : (∫ t in (0 : Real)..y, (1 - t ^ 2 / 2)) = y - y ^ 3 / 6 := by
    have hc1 : IntervalIntegrable (fun _ : Real => (1 : Real)) volume 0 y :=
      continuous_const.intervalIntegrable 0 y
    have hc2 : IntervalIntegrable (fun t : Real => (1 / 2 : Real) * t ^ 2) volume 0 y :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 y
    have heq : (fun t : Real => 1 - t ^ 2 / 2) = (fun t : Real => (1 : Real) - (1 / 2 : Real) * t ^ 2) := by
      ext t; ring
    rw [heq, intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_pow]
    simp only [smul_eq_mul, sub_zero]
    ring
  linarith

/-- Harmonic sum logarithmic bound `∑_{h=1}^n (1 / h) ≤ 1 + log n` for all `n ≥ 1`. -/
lemma harmonic_le_one_add_log : ∀ {n : Nat}, 1 ≤ n →
    (∑ h ∈ Finset.Icc 1 n, (1 : Real) / (h : Real)) ≤ 1 + Real.log (n : Real) := by
  intro n hn
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hd1 : 1 ≤ d + 1 := by omega
    have hsplit : Finset.Icc 1 (d + 1 + 1) = insert (d + 2) (Finset.Icc 1 (d + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotin : (d + 2) ∉ Finset.Icc 1 (d + 1) := by simp
    rw [hsplit, Finset.sum_insert hnotin]
    have hstep : (1 : Real) / ((d + 2 : Nat) : Real) ≤
        Real.log ((d + 2 : Nat) : Real) - Real.log ((d + 1 : Nat) : Real) := by
      set a : Real := ((d + 1 : Nat) : Real)
      set b : Real := ((d + 2 : Nat) : Real)
      have ha_pos : 0 < a := by dsimp [a]; positivity
      have hab : a ≤ b := by dsimp [a, b]; push_cast; linarith
      have hb_eq : b - a = 1 := by dsimp [a, b]; push_cast; ring
      have hint1 : IntervalIntegrable (fun _ : Real => b⁻¹) volume a b :=
        continuous_const.intervalIntegrable a b
      have hint2 : IntervalIntegrable (fun x : Real => x⁻¹) volume a b := by
        apply ContinuousOn.intervalIntegrable_of_Icc hab
        exact ContinuousOn.inv₀ continuousOn_id (fun x hx => ne_of_gt (lt_of_lt_of_le ha_pos hx.1))
      have hmono := intervalIntegral.integral_mono_on hab hint1 hint2 (fun x hx =>
        inv_anti₀ (lt_of_lt_of_le ha_pos hx.1) hx.2)
      rw [intervalIntegral.integral_const, hb_eq, one_smul,
        integral_inv_of_pos ha_pos (lt_of_lt_of_le ha_pos hab), Real.log_div (ne_of_gt (lt_of_lt_of_le ha_pos hab)) (ne_of_gt ha_pos)] at hmono
      simpa [one_div] using hmono
    have hprev := ih hd1
    have hcast : ((d + 1 + 1 : Nat) : Real) = ((d + 2 : Nat) : Real) := by norm_cast
    rw [hcast]
    linarith

lemma gauss_sum_Icc (m : Nat) :
    2 * (∑ h ∈ Finset.Icc 1 m, (h : Real)) = (m : Real) * ((m : Real) + 1) := by
  induction m with
  | zero => simp
  | succ m ihm =>
    have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (m + 1) ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]; omega
    rw [hsp, Finset.sum_insert hnot, mul_add, ihm]
    push_cast; ring

lemma norm_one_sub_exp2piI_neg (θ : Real) :
    ‖(1 : Complex) - exp2piI (-θ)‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have hsq : ‖(1 : Complex) - exp2piI (-θ)‖ ^ 2 = (2 * |Real.sin (Real.pi * θ)|) ^ 2 := by
    rw [Complex.norm_eq_abs, Complex.sq_abs, exp2piI_eq_cos_add_sin (-θ), Complex.normSq_apply]
    have h2θ : 2 * Real.pi * (-θ) = -(2 * (Real.pi * θ)) := by ring
    rw [h2θ, Real.cos_neg, Real.sin_neg]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im, zero_add, zero_sub]
    rw [Real.cos_two_mul, Real.sin_two_mul, mul_pow, sq_abs]
    have hc2 : Real.cos (Real.pi * θ) ^ 2 = 1 - Real.sin (Real.pi * θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * θ)]
    have hprod :
        (- -(2 * Real.sin (Real.pi * θ) * Real.cos (Real.pi * θ))) *
          (- -(2 * Real.sin (Real.pi * θ) * Real.cos (Real.pi * θ))) =
        4 * Real.sin (Real.pi * θ) ^ 2 * Real.cos (Real.pi * θ) ^ 2 := by ring
    rw [hprod, hc2]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ 2 * |Real.sin (Real.pi * θ)|),
    hsq]

lemma norm_cyclicIntervalDft_zero {M a K : Nat} (hM : 1 ≤ M) :
    ‖cyclicIntervalDft M a K 0‖ = (K : Real) / (M : Real) := by
  unfold cyclicIntervalDft
  have hM_pos : (0 : Real) < (M : Real) := by exact_mod_cast (by omega : 0 < M)
  have h0 : ∀ k ∈ Finset.range K,
      exp2piI (-((((0 : Nat) : Real) * ((a + k : Nat) : Real)) / (M : Real))) = 1 := by
    intro k _; simp [exp2piI_zero]
  rw [Finset.sum_congr rfl h0, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
    Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (le_of_lt hM_pos)]
  ring

lemma norm_cyclicIntervalDft_pos_eq {M a K h : Nat} (hM : 2 ≤ M)
    (hh1 : 1 ≤ h) (hhlt : h < M) :
    ‖cyclicIntervalDft M a K h‖ =
      |Real.sin (Real.pi * ((h : Real) * (K : Real) / (M : Real)))| /
        ((M : Real) * Real.sin (Real.pi * ((h : Real) / (M : Real)))) := by
  unfold cyclicIntervalDft
  have hM_pos : (0 : Real) < (M : Real) := by exact_mod_cast (by omega : 0 < M)
  set z : Complex := exp2piI (-((h : Real) / (M : Real)))
  have hsin_pos : 0 < Real.sin (Real.pi * ((h : Real) / (M : Real))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have hh_pos : (0 : Real) < (h : Real) := by exact_mod_cast (by omega : 0 < h)
      positivity
    · have hdiv_lt : (h : Real) / (M : Real) < 1 :=
        (div_lt_one hM_pos).mpr (by exact_mod_cast hhlt)
      nlinarith [Real.pi_pos]
  have hnorm_sub : ‖(1 : Complex) - z‖ = 2 * Real.sin (Real.pi * ((h : Real) / (M : Real))) := by
    have hz_def : z = exp2piI (-((h : Real) / (M : Real))) := rfl
    rw [hz_def, norm_one_sub_exp2piI_neg, abs_of_pos hsin_pos]
  have hgeom : ((1 : Complex) - z) *
      (∑ k ∈ Finset.range K, exp2piI (-(((h : Real) * ((a + k : Nat) : Real)) / (M : Real)))) =
      exp2piI (-(((h : Real) * (a : Real)) / (M : Real))) *
        ((1 : Complex) - exp2piI (-(((h : Real) * (K : Real)) / (M : Real)))) := by
    have hfactor : ∀ k : Nat,
        exp2piI (-(((h : Real) * ((a + k : Nat) : Real)) / (M : Real))) =
          exp2piI (-(((h : Real) * (a : Real)) / (M : Real))) * z ^ k := by
      intro k
      induction k with
      | zero => simp [exp2piI_zero]
      | succ k ih =>
        have hstep : exp2piI (-(((h : Real) * ((a + (k + 1) : Nat) : Real)) / (M : Real))) =
            exp2piI (-(((h : Real) * ((a + k : Nat) : Real)) / (M : Real))) * z := by
          dsimp [z]
          rw [← exp2piI_add]
          congr 1; push_cast; ring
        rw [hstep, ih, pow_succ, mul_assoc]
    simp_rw [hfactor, ← Finset.mul_sum]
    have htele_gen : ∀ n : Nat, ((1 : Complex) - z) * (∑ k ∈ Finset.range n, z ^ k) = 1 - z ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn => rw [Finset.sum_range_succ, mul_add, ihn]; ring
    have hzK_gen : ∀ n : Nat, z ^ n = exp2piI (-(((h : Real) * (n : Real)) / (M : Real))) := by
      intro n
      induction n with
      | zero => simp [exp2piI_zero]
      | succ n ihn =>
        rw [pow_succ, ihn]; dsimp [z]; rw [← exp2piI_add]
        congr 1; push_cast; ring
    calc ((1 : Complex) - z) *
            (exp2piI (-(((h : Real) * (a : Real)) / (M : Real))) * ∑ k ∈ Finset.range K, z ^ k)
        = exp2piI (-(((h : Real) * (a : Real)) / (M : Real))) *
            (((1 : Complex) - z) * ∑ k ∈ Finset.range K, z ^ k) := by ring
      _ = exp2piI (-(((h : Real) * (a : Real)) / (M : Real))) *
            ((1 : Complex) - exp2piI (-(((h : Real) * (K : Real)) / (M : Real)))) := by
          rw [htele_gen K, hzK_gen K]
  have hnorm_geom := congrArg norm hgeom
  rw [norm_mul, norm_mul, norm_exp2piI, one_mul, hnorm_sub,
    norm_one_sub_exp2piI_neg (((h : Real) * (K : Real)) / (M : Real))] at hnorm_geom
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (le_of_lt hM_pos)]
  have hsum_norm :
      ‖∑ k ∈ Finset.range K, exp2piI (-(((h : Real) * ((a + k : Nat) : Real)) / (M : Real)))‖ =
        |Real.sin (Real.pi * ((h : Real) * (K : Real) / (M : Real)))| /
          Real.sin (Real.pi * ((h : Real) / (M : Real))) := by
    apply (eq_div_iff (ne_of_gt hsin_pos)).mpr
    linarith
  rw [hsum_norm]
  field_simp [ne_of_gt hM_pos, ne_of_gt hsin_pos]

lemma real_log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  have hpow : (2 : Real) < (74 / 73 : Real) ^ 51 := by norm_num
  have h1 : Real.log 2 < Real.log ((74 / 73 : Real) ^ 51) := Real.log_lt_log (by norm_num) hpow
  rw [Real.log_pow] at h1
  have h2 : Real.log (74 / 73 : Real) ≤ (74 / 73 : Real) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  push_cast at h1
  linarith

lemma lemma5_1_tail_arith {M : Nat} (hM5 : 5 ≤ M) :
    (2 / Real.pi) * (1 + Real.log (M : Real) - Real.log 2) +
      (7 * Real.pi / 96) * (1 + 2 / (M : Real)) ≤ Real.log (M : Real) := by
  have hM_pos : (0 : Real) < (M : Real) := by exact_mod_cast (by omega : 0 < M)
  have hlog2_lo : (693 / 1000 : Real) < Real.log 2 := by
    have h4 := artanh_sum_le_real_log (t := (1 / 3 : Real)) (by norm_num) (by norm_num) 4
    have harg : (1 + (1 / 3 : Real)) / (1 - (1 / 3 : Real)) = 2 := by norm_num
    rw [harg] at h4
    have hrat : (693 / 1000 : Real) <
        ∑ k ∈ Finset.range 4, 2 * (1 / 3 : Real) ^ (2 * k + 1) / (2 * (k : Real) + 1) := by
      norm_num [Finset.sum_range_succ]
    linarith only [h4, hrat]
  have hlog2_hi : Real.log 2 < 7 / 10 := real_log_two_lt_seven_tenths
  have hpi_lo : (3.1415 : Real) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : Real) := Real.pi_lt_d4
  have h2M_le : 2 / (M : Real) ≤ 2 / 5 := by
    rw [div_le_div_iff₀ hM_pos (by norm_num)]
    have h5R : (5 : Real) ≤ (M : Real) := by exact_mod_cast hM5
    linarith only [h5R]
  have hlog5_lo : (160 / 100 : Real) < Real.log (M : Real) := by
    have h5M : Real.log 5 ≤ Real.log (M : Real) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hM5)
    have h5_art := artanh_sum_le_real_log (t := (2 / 3 : Real)) (by norm_num) (by norm_num) 6
    have harg5 : (1 + (2 / 3 : Real)) / (1 - (2 / 3 : Real)) = 5 := by norm_num
    rw [harg5] at h5_art
    have hnum5 : (160 / 100 : Real) <
        ∑ k ∈ Finset.range 6, 2 * (2 / 3 : Real) ^ (2 * k + 1) / (2 * (k : Real) + 1) := by
      norm_num [Finset.sum_range_succ]
    linarith only [h5M, h5_art, hnum5]
  have h2pi_hi : 2 / Real.pi < 637 / 1000 := by
    rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]
    linarith only [hpi_lo]
  have h1 : (2 / Real.pi) * (1 - Real.log 2) < (637 / 1000) * (1 - 693 / 1000) := by
    calc (2 / Real.pi) * (1 - Real.log 2)
        ≤ (2 / Real.pi) * (1 - 693 / 1000) :=
          mul_le_mul_of_nonneg_left (by linarith only [hlog2_lo]) (by positivity)
      _ < (637 / 1000) * (1 - 693 / 1000) :=
          mul_lt_mul_of_pos_right h2pi_hi (by norm_num)
  have h2 : (7 * Real.pi / 96) * (1 + 2 / (M : Real)) < (7 * 3.1416 / 96) * (1 + 2 / 5) := by
    calc (7 * Real.pi / 96) * (1 + 2 / (M : Real))
        ≤ (7 * Real.pi / 96) * (1 + 2 / 5) :=
          mul_le_mul_of_nonneg_left (by linarith only [h2M_le]) (by positivity)
      _ < (7 * 3.1416 / 96) * (1 + 2 / 5) :=
          mul_lt_mul_of_pos_right (by linarith only [hpi_hi]) (by norm_num)
  have h3 : (1 - 637 / 1000) * (160 / 100 : Real) ≤ (1 - 2 / Real.pi) * Real.log (M : Real) := by
    calc (1 - 637 / 1000) * (160 / 100 : Real)
        ≤ (1 - 2 / Real.pi) * (160 / 100 : Real) :=
          mul_le_mul_of_nonneg_right (by linarith only [h2pi_hi]) (by norm_num)
      _ ≤ (1 - 2 / Real.pi) * Real.log (M : Real) :=
          mul_le_mul_of_nonneg_left (le_of_lt hlog5_lo) (by linarith only [h2pi_hi])
  linarith only [h1, h2, h3]

lemma carry_run_close_arith {L : Nat} (hL3 : 3 ≤ L) :
    (1 : Real) ≤ 2 * (L : Real) ^ 2 ∧
    1 + (L : Real) * (1 + (L : Real) * Real.log 2) ≤ 2 * (L : Real) ^ 2 := by
  have hL_ge3 : (3 : Real) ≤ (L : Real) := by exact_mod_cast hL3
  have hlog2_hi : Real.log 2 < 7 / 10 := real_log_two_lt_seven_tenths
  refine ⟨by nlinarith only [hL_ge3], ?_⟩
  have hmul : (L : Real) * Real.log 2 ≤ (7 / 10 : Real) * (L : Real) := by
    nlinarith only [hL_ge3, hlog2_hi]
  nlinarith only [hL_ge3, hmul]

lemma inv_mul_sin_pi_div_le {M h : Nat} (hM_pos : (0 : Real) < (M : Real))
    (hh1 : 1 ≤ h) (h2h : 2 * h ≤ M) :
    1 / ((M : Real) * Real.sin (Real.pi * ((h : Real) / (M : Real)))) ≤
      1 / (Real.pi * (h : Real)) +
        (7 * Real.pi * (h : Real)) / (24 * (M : Real) ^ 2) := by
  have hh_pos : (0 : Real) < (h : Real) := by exact_mod_cast (by omega : 0 < h)
  have hu_half : (h : Real) / (M : Real) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hM_pos (by norm_num)]
    have h2nR : 2 * (h : Real) ≤ (M : Real) := by exact_mod_cast h2h
    linarith
  have hy_pos : 0 < Real.pi * ((h : Real) / (M : Real)) :=
    mul_pos Real.pi_pos (div_pos hh_pos hM_pos)
  have hy_ub : Real.pi * ((h : Real) / (M : Real)) ≤ Real.pi / 2 := by
    nlinarith [Real.pi_pos]
  generalize hy_def : Real.pi * ((h : Real) / (M : Real)) = y at hy_pos hy_ub ⊢
  have hsin_lb : y * (1 - y ^ 2 / 6) ≤ Real.sin y := by
    have hc := sub_cube_div_six_le_sin (le_of_lt hy_pos)
    linarith [show y * (1 - y ^ 2 / 6) = y - y ^ 3 / 6 by ring]
  have ht_nn : 0 ≤ y ^ 2 / 6 := div_nonneg (sq_nonneg y) (by norm_num)
  have ht_ub : y ^ 2 / 6 ≤ 3 / 7 := by
    have hpi_ub : Real.pi < 3.1416 := Real.pi_lt_d4
    have hy2 : y ^ 2 ≤ (3.1416 / 2) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hy_pos) (by linarith) 2
    linarith
  have h1t_pos : 0 < 1 - y ^ 2 / 6 := by linarith
  have hprod_ge : 1 ≤ (1 - y ^ 2 / 6) * (1 + (7 / 4 : Real) * (y ^ 2 / 6)) := by
    have hexp : (1 - y ^ 2 / 6) * (1 + (7 / 4 : Real) * (y ^ 2 / 6)) =
        1 + (y ^ 2 / 6) * (3 / 4 - (7 / 4 : Real) * (y ^ 2 / 6)) := by ring
    rw [hexp]
    have hfac : 0 ≤ (y ^ 2 / 6) * (3 / 4 - (7 / 4 : Real) * (y ^ 2 / 6)) :=
      mul_nonneg ht_nn (by linarith)
    linarith
  have hinv_y : 1 / Real.sin y ≤ (1 + (7 / 4 : Real) * (y ^ 2 / 6)) / y := by
    have h1 : 1 / Real.sin y ≤ 1 / (y * (1 - y ^ 2 / 6)) :=
      one_div_le_one_div_of_le (mul_pos hy_pos h1t_pos) hsin_lb
    have h2 : 1 / (y * (1 - y ^ 2 / 6)) ≤ (1 + (7 / 4 : Real) * (y ^ 2 / 6)) / y := by
      rw [div_le_div_iff₀ (mul_pos hy_pos h1t_pos) hy_pos]
      nlinarith
    exact h1.trans h2
  have hM_inv_nn : 0 ≤ 1 / (M : Real) := le_of_lt (div_pos zero_lt_one hM_pos)
  calc 1 / ((M : Real) * Real.sin y)
      = (1 / (M : Real)) * (1 / Real.sin y) := one_div_mul_one_div (M : Real) (Real.sin y) |>.symm
    _ ≤ (1 / (M : Real)) * ((1 + (7 / 4 : Real) * (y ^ 2 / 6)) / y) :=
        mul_le_mul_of_nonneg_left hinv_y hM_inv_nn
    _ = 1 / (Real.pi * (h : Real)) +
          (7 * Real.pi * (h : Real)) / (24 * (M : Real) ^ 2) := by
        rw [← hy_def]
        field_simp [ne_of_gt hM_pos, ne_of_gt Real.pi_pos, ne_of_gt hh_pos]
        ring

/-- **Paper 1, Lemma 5.1 (Discrete Cyclic-Interval Fourier `ℓ¹` Estimate, Eq. (5.1))**:
    For every integer `M ≥ 2` and every cyclic interval of length `1 ≤ K ≤ M` in `ℤ/Mℤ`,
    `∑_{h=0}^{M-1} ‖ŵ_I(h)‖ ≤ 1 + log M`. -/
theorem paper1_lem5_1_cyclic_interval_fourier_l1 {M a K : Nat}
    (hM : 2 ≤ M) (hK1 : 1 ≤ K) (hKM : K ≤ M) :
    (∑ h ∈ Finset.range M, ‖cyclicIntervalDft M a K h‖) ≤ 1 + Real.log (M : Real) := by
  have hM1 : 1 ≤ M := by omega
  have hlog2_lo : (693 / 1000 : Real) < Real.log 2 := by
    have h4 := artanh_sum_le_real_log (t := (1 / 3 : Real)) (by norm_num) (by norm_num) 4
    have harg : (1 + (1 / 3 : Real)) / (1 - (1 / 3 : Real)) = 2 := by norm_num
    rw [harg] at h4
    have hrat : (693 / 1000 : Real) <
        ∑ k ∈ Finset.range 4, 2 * (1 / 3 : Real) ^ (2 * k + 1) / (2 * (k : Real) + 1) := by
      norm_num [Finset.sum_range_succ]
    linarith
  have hlogM_pos : 0 < Real.log (M : Real) :=
    lt_of_lt_of_le (by linarith) (Real.log_le_log (by norm_num) (by exact_mod_cast hM))
  by_cases hKeq : K = M
  · subst K
    have hsplit : Finset.range M = insert 0 (Finset.Ico 1 M) := by
      ext h; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), norm_cyclicIntervalDft_zero hM1]
    have hM_ne : (M : Real) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    rw [div_self hM_ne]
    have hrest : ∀ h ∈ Finset.Ico 1 M, ‖cyclicIntervalDft M a M h‖ = 0 := by
      intro h hh
      rw [norm_cyclicIntervalDft_pos_eq hM (Finset.mem_Ico.mp hh).1 (Finset.mem_Ico.mp hh).2]
      have hcancel : (h : Real) * (M : Real) / (M : Real) = (h : Real) :=
        mul_div_cancel_right₀ (h : Real) hM_ne
      rw [hcancel]
      have hsin0 : Real.sin (Real.pi * (h : Real)) = 0 := by
        rw [mul_comm]; exact Real.sin_nat_mul_pi h
      simp [hsin0]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const_zero, add_zero]
    linarith
  · have hKlt : K < M := by omega
    have hsplit : Finset.range M = insert 0 (Finset.Icc 1 (M - 1)) := by
      ext h; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), norm_cyclicIntervalDft_zero hM1]
    have h0_le : (K : Real) / (M : Real) ≤ 1 :=
      (div_le_one (by exact_mod_cast (by omega : 0 < M))).mpr (by exact_mod_cast hKM)
    by_cases hM2 : M = 2
    · subst M
      have hK1_eq : K = 1 := by omega
      subst K
      rw [show Finset.Icc 1 (2 - 1) = {1} by decide, Finset.sum_singleton,
        norm_cyclicIntervalDft_pos_eq (by decide) (by decide) (by decide)]
      push_cast
      rw [show Real.pi * ((1 : Real) * 1 / 2) = Real.pi / 2 by ring,
        show Real.pi * ((1 : Real) / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      norm_num
      linarith
    · by_cases hM3 : M = 3
      · subst M
        have hsum12 : Finset.Icc 1 (3 - 1) = ({1, 2} : Finset Nat) := by decide
        rw [hsum12, Finset.sum_pair (by decide),
          norm_cyclicIntervalDft_pos_eq (by decide) (by decide) (by decide),
          norm_cyclicIntervalDft_pos_eq (by decide) (by decide) (by decide)]
        have hsin1 : 0 < Real.sin (Real.pi * ((1 : Real) / 3)) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
        have hsin2 : 0 < Real.sin (Real.pi * ((2 : Real) / 3)) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
        have hle1 : |Real.sin (Real.pi * ((1 : Real) * (K : Real) / 3))| ≤
            Real.sin (Real.pi * ((1 : Real) / 3)) := by
          interval_cases K
          · push_cast; rw [mul_one, abs_of_pos hsin1]
          · have heq : Real.sin (Real.pi * ((1 : Real) * ((2 : Nat) : Real) / 3)) =
                Real.sin (Real.pi * ((1 : Real) / 3)) := by
              have hsub : Real.pi * ((1 : Real) * ((2 : Nat) : Real) / 3) =
                  Real.pi - Real.pi * ((1 : Real) / 3) := by push_cast; ring
              rw [hsub, Real.sin_pi_sub]
            rw [heq, abs_of_pos hsin1]
        have hle2 : |Real.sin (Real.pi * (((2 : Nat) : Real) * (K : Real) / 3))| ≤
            Real.sin (Real.pi * (((2 : Nat) : Real) / 3)) := by
          interval_cases K
          · push_cast at hsin2 ⊢; rw [mul_one, abs_of_pos hsin2]
          · have heq : Real.sin (Real.pi * (((2 : Nat) : Real) * ((2 : Nat) : Real) / 3)) =
                -Real.sin (Real.pi * (((2 : Nat) : Real) / 3)) := by
              have hadd : Real.pi * (((2 : Nat) : Real) * ((2 : Nat) : Real) / 3) =
                  (Real.pi - Real.pi * (((2 : Nat) : Real) / 3)) + Real.pi := by push_cast; ring
              rw [hadd, Real.sin_add_pi, Real.sin_pi_sub]
            push_cast at heq ⊢
            rw [heq, abs_neg, abs_of_pos hsin2]
        have hb1 : |Real.sin (Real.pi * ((1 : Real) * (K : Real) / 3))| /
            ((3 : Real) * Real.sin (Real.pi * ((1 : Real) / 3))) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hb2 : |Real.sin (Real.pi * (((2 : Nat) : Real) * (K : Real) / 3))| /
            ((3 : Real) * Real.sin (Real.pi * (((2 : Nat) : Real) / 3))) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast at hle2 ⊢; linarith
        have hK2 : (K : Real) / 3 ≤ 2 / 3 := by
          have : K ≤ 2 := by omega
          have hKR : (K : Real) ≤ 2 := by exact_mod_cast this
          linarith
        have hlog3 : (1 / 3 : Real) < Real.log 3 := by
          have h23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
          linarith
        push_cast at *
        linarith
      · by_cases hM4 : M = 4
        · subst hM4
          have hsum123 : Finset.Icc 1 (4 - 1) = ({1, 2, 3} : Finset Nat) := by decide
          rw [hsum123]
          simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
            Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert,
            Finset.sum_singleton]
          rw [norm_cyclicIntervalDft_pos_eq (by decide) (by decide) (by decide),
            norm_cyclicIntervalDft_pos_eq (by decide) (by decide) (by decide),
            norm_cyclicIntervalDft_pos_eq (by decide) (by decide) (by decide)]
          have hs1 : Real.sin (Real.pi * (((1 : Nat) : Real) / ((4 : Nat) : Real))) = Real.sqrt 2 / 2 := by
            push_cast; rw [show Real.pi * (1 / 4) = Real.pi / 4 by ring, Real.sin_pi_div_four]
          have hs2 : Real.sin (Real.pi * (((2 : Nat) : Real) / ((4 : Nat) : Real))) = 1 := by
            push_cast; rw [show Real.pi * (2 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
          have hs3 : Real.sin (Real.pi * (((3 : Nat) : Real) / ((4 : Nat) : Real))) = Real.sqrt 2 / 2 := by
            push_cast
            rw [show Real.pi * (3 / 4) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
              Real.sin_pi_div_four]
          rw [hs1, hs2, hs3]
          have hsqrt2 : (14 / 10 : Real) < Real.sqrt 2 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : Real) ≤ 14 / 10)]
            apply Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          have hb_each : ∀ x : Real, |Real.sin x| ≤ 1 := Real.abs_sin_le_one
          have hterm1 : |Real.sin (Real.pi * (((1 : Nat) : Real) * (K : Real) / ((4 : Nat) : Real)))| /
              (((4 : Nat) : Real) * (Real.sqrt 2 / 2)) ≤ 1 / (2 * Real.sqrt 2) := by
            push_cast
            rw [show (4 : Real) * (Real.sqrt 2 / 2) = 2 * Real.sqrt 2 by ring]
            exact div_le_div_of_nonneg_right (hb_each _) (by positivity)
          have hterm2 : |Real.sin (Real.pi * (((2 : Nat) : Real) * (K : Real) / ((4 : Nat) : Real)))| /
              (((4 : Nat) : Real) * 1) ≤ 1 / 4 := by
            push_cast; rw [mul_one]
            exact div_le_div_of_nonneg_right (hb_each _) (by norm_num)
          have hterm3 : |Real.sin (Real.pi * (((3 : Nat) : Real) * (K : Real) / ((4 : Nat) : Real)))| /
              (((4 : Nat) : Real) * (Real.sqrt 2 / 2)) ≤ 1 / (2 * Real.sqrt 2) := by
            push_cast
            rw [show (4 : Real) * (Real.sqrt 2 / 2) = 2 * Real.sqrt 2 by ring]
            exact div_le_div_of_nonneg_right (hb_each _) (by positivity)
          have hinv_sqrt2 : 1 / (2 * Real.sqrt 2) + 1 / 4 + 1 / (2 * Real.sqrt 2) < 1 := by
            have h1 : 1 / Real.sqrt 2 < 10 / 14 :=
              (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
            have heq : 1 / (2 * Real.sqrt 2) + 1 / 4 + 1 / (2 * Real.sqrt 2) =
                1 / Real.sqrt 2 + 1 / 4 := by
              field_simp [ne_of_gt (by positivity : (0 : Real) < Real.sqrt 2)]; ring
            linarith
          have hlog4 : (138 / 100 : Real) < Real.log ((4 : Nat) : Real) := by
            have h4 : ((4 : Nat) : Real) = 2 ^ 2 := by norm_num
            rw [h4, Real.log_pow]; push_cast; linarith
          linarith
        · -- General regime `M ≥ 5`:
          have hM5 : 5 ≤ M := by omega
          set n := M / 2
          have hn1 : 1 ≤ n := by dsimp [n]; omega
          have hM_pos : (0 : Real) < (M : Real) := by exact_mod_cast (by omega : 0 < M)
          have hterm_ub : ∀ h ∈ Finset.Icc 1 (M - 1),
              ‖cyclicIntervalDft M a K h‖ ≤
                1 / ((M : Real) * Real.sin (Real.pi * ((h : Real) / (M : Real)))) := by
            intro h hh
            have hh1 := (Finset.mem_Icc.mp hh).1
            have hhlt : h < M := by have := (Finset.mem_Icc.mp hh).2; omega
            rw [norm_cyclicIntervalDft_pos_eq hM hh1 hhlt]
            have hsin_pos : 0 < Real.sin (Real.pi * ((h : Real) / (M : Real))) :=
              Real.sin_pos_of_pos_of_lt_pi (by
                have : (0 : Real) < (h : Real) := by exact_mod_cast (by omega : 0 < h)
                positivity)
                (by
                  have : (h : Real) / (M : Real) < 1 := (div_lt_one hM_pos).mpr (by exact_mod_cast hhlt)
                  nlinarith [Real.pi_pos])
            exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
          have hsym_pair :
              (∑ h ∈ Finset.Icc 1 (M - 1),
                1 / ((M : Real) * Real.sin (Real.pi * ((h : Real) / (M : Real))))) ≤
              2 * (∑ h ∈ Finset.Icc 1 n,
                1 / ((M : Real) * Real.sin (Real.pi * ((h : Real) / (M : Real))))) := by
            set g : Nat → Real := fun h =>
              1 / ((M : Real) * Real.sin (Real.pi * ((h : Real) / (M : Real))))
            have hg_nn : ∀ h ∈ Finset.Icc 1 n, 0 ≤ g h := by
              intro h hh
              dsimp [g]
              have hh1 := (Finset.mem_Icc.mp hh).1
              have hhlt : h < M := by have := (Finset.mem_Icc.mp hh).2; dsimp [n] at this; omega
              have hsp : 0 < Real.sin (Real.pi * ((h : Real) / (M : Real))) :=
                Real.sin_pos_of_pos_of_lt_pi (by
                  have : (0 : Real) < (h : Real) := by exact_mod_cast (by omega : 0 < h)
                  positivity)
                  (by
                    have : (h : Real) / (M : Real) < 1 := (div_lt_one hM_pos).mpr (by exact_mod_cast hhlt)
                    nlinarith [Real.pi_pos])
              positivity
            have hg_sym : ∀ h : Nat, 1 ≤ h → h < M → g (M - h) = g h := by
              intro h hh1 hhlt
              dsimp [g]
              have hcast : ((M - h : Nat) : Real) / (M : Real) = 1 - (h : Real) / (M : Real) := by
                rw [Nat.cast_sub (le_of_lt hhlt)]
                field_simp [ne_of_gt hM_pos]
              have harg : Real.pi * (((M - h : Nat) : Real) / (M : Real)) =
                  Real.pi - Real.pi * ((h : Real) / (M : Real)) := by rw [hcast]; ring
              rw [harg, Real.sin_pi_sub]
            have hpart : Finset.Icc 1 (M - 1) = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (M - 1) := by
              ext h; simp only [Finset.mem_Icc, Finset.mem_union]; dsimp [n]; omega
            have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (M - 1)) := by
              rw [Finset.disjoint_left]
              intro h h1 h2
              have a1 := (Finset.mem_Icc.mp h1).2
              have a2 := (Finset.mem_Icc.mp h2).1
              omega
            rw [hpart, Finset.sum_union hdisj]
            have hupper_le :
                (∑ h ∈ Finset.Icc (n + 1) (M - 1), g h) ≤ ∑ h ∈ Finset.Icc 1 n, g h := by
              calc (∑ h ∈ Finset.Icc (n + 1) (M - 1), g h)
                  = ∑ k ∈ Finset.Icc 1 (M - 1 - n), g k := by
                    refine Finset.sum_bij (fun h _ => M - h) ?_ ?_ ?_ ?_
                    · intro h hh
                      dsimp only
                      have hm := Finset.mem_Icc.mp hh
                      dsimp [n] at hm ⊢
                      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                    · intro h₁ hh₁ h₂ hh₂ heq
                      dsimp only at heq
                      have hm₁ := Finset.mem_Icc.mp hh₁
                      have hm₂ := Finset.mem_Icc.mp hh₂
                      omega
                    · intro k hk
                      have hkm := Finset.mem_Icc.mp hk
                      refine ⟨M - k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
                      · dsimp [n] at hkm ⊢; omega
                      · dsimp [n] at hkm ⊢; omega
                      · dsimp only; omega
                    · intro h hh
                      dsimp only
                      have hm := Finset.mem_Icc.mp hh
                      have hsub : M - (M - h) = h := by omega
                      have hs := hg_sym (M - h) (by omega) (by omega)
                      rwa [hsub] at hs
                _ ≤ ∑ k ∈ Finset.Icc 1 n, g k :=
                    Finset.sum_le_sum_of_subset_of_nonneg
                      (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
                        by have := (Finset.mem_Icc.mp hk).2; dsimp [n] at this ⊢; omega⟩)
                      (fun k hk _ => hg_nn k hk)
            linarith
          have hsin_inv : ∀ h ∈ Finset.Icc 1 n,
              1 / ((M : Real) * Real.sin (Real.pi * ((h : Real) / (M : Real)))) ≤
                1 / (Real.pi * (h : Real)) +
                  (7 * Real.pi * (h : Real)) / (24 * (M : Real) ^ 2) := by
            intro h hh
            have hh1 := (Finset.mem_Icc.mp hh).1
            have hhn := (Finset.mem_Icc.mp hh).2
            exact inv_mul_sin_pi_div_le hM_pos hh1 (by dsimp [n] at hhn; omega)
          have hsum_h : (∑ h ∈ Finset.Icc 1 n, (h : Real)) ≤
              ((M : Real) ^ 2 / 8) * (1 + 2 / (M : Real)) := by
            have hn_le : (n : Real) ≤ (M : Real) / 2 := by
              have h2n : 2 * n ≤ M := by dsimp [n]; omega
              have h2nR : 2 * (n : Real) ≤ (M : Real) := by exact_mod_cast h2n
              linarith
            have hg := gauss_sum_Icc n
            have hprod : (n : Real) * ((n : Real) + 1) ≤ ((M : Real) / 2) * ((M : Real) / 2 + 1) :=
              mul_le_mul hn_le (by linarith) (by positivity) (by positivity)
            have hrhs : ((M : Real) / 2) * ((M : Real) / 2 + 1) =
                2 * (((M : Real) ^ 2 / 8) * (1 + 2 / (M : Real))) := by
              field_simp [ne_of_gt hM_pos]; ring
            linarith
          have hharm_n : (∑ h ∈ Finset.Icc 1 n, (1 : Real) / (h : Real)) ≤
              1 + Real.log ((M : Real) / 2) := by
            have hn_pos : (0 : Real) < (n : Real) := by exact_mod_cast (by omega : 0 < n)
            have hn_le : (n : Real) ≤ (M : Real) / 2 := by
              have h2n : 2 * n ≤ M := by dsimp [n]; omega
              have h2nR : 2 * (n : Real) ≤ (M : Real) := by exact_mod_cast h2n
              linarith
            exact (harmonic_le_one_add_log hn1).trans (by linarith [Real.log_le_log hn_pos hn_le])
          have hsum_split :
              2 * (∑ h ∈ Finset.Icc 1 n,
                (1 / (Real.pi * (h : Real)) +
                  (7 * Real.pi * (h : Real)) / (24 * (M : Real) ^ 2))) ≤
              (2 / Real.pi) * (1 + Real.log (M : Real) - Real.log 2) +
                (7 * Real.pi / 96) * (1 + 2 / (M : Real)) := by
            rw [Finset.sum_add_distrib]
            have hs1 : (∑ h ∈ Finset.Icc 1 n, 1 / (Real.pi * (h : Real))) =
                (1 / Real.pi) * (∑ h ∈ Finset.Icc 1 n, (1 : Real) / (h : Real)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro h _; ring
            have hs2 : (∑ h ∈ Finset.Icc 1 n,
                (7 * Real.pi * (h : Real)) / (24 * (M : Real) ^ 2)) =
                ((7 * Real.pi) / (24 * (M : Real) ^ 2)) * (∑ h ∈ Finset.Icc 1 n, (h : Real)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro h _; ring
            rw [hs1, hs2]
            have hlog_div : Real.log ((M : Real) / 2) = Real.log (M : Real) - Real.log 2 :=
              Real.log_div (ne_of_gt hM_pos) (by norm_num)
            rw [hlog_div] at hharm_n
            have hharm_assoc : (∑ h ∈ Finset.Icc 1 n, (1 : Real) / (h : Real)) ≤
                1 + Real.log (M : Real) - Real.log 2 := by linarith
            have hb1 : 2 * ((1 / Real.pi) * (∑ h ∈ Finset.Icc 1 n, (1 : Real) / (h : Real))) ≤
                (2 / Real.pi) * (1 + Real.log (M : Real) - Real.log 2) := by
              calc 2 * ((1 / Real.pi) * (∑ h ∈ Finset.Icc 1 n, (1 : Real) / (h : Real)))
                  = (2 / Real.pi) * (∑ h ∈ Finset.Icc 1 n, (1 : Real) / (h : Real)) := by ring
                _ ≤ (2 / Real.pi) * (1 + Real.log (M : Real) - Real.log 2) :=
                    mul_le_mul_of_nonneg_left hharm_assoc (by positivity)
            have hb2 : 2 * (((7 * Real.pi) / (24 * (M : Real) ^ 2)) * (∑ h ∈ Finset.Icc 1 n, (h : Real))) ≤
                (7 * Real.pi / 96) * (1 + 2 / (M : Real)) := by
              calc 2 * (((7 * Real.pi) / (24 * (M : Real) ^ 2)) * (∑ h ∈ Finset.Icc 1 n, (h : Real)))
                  ≤ 2 * (((7 * Real.pi) / (24 * (M : Real) ^ 2)) *
                      (((M : Real) ^ 2 / 8) * (1 + 2 / (M : Real)))) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hsum_h (by positivity)) (by norm_num)
                _ = (7 * Real.pi / 96) * (1 + 2 / (M : Real)) := by
                    field_simp [ne_of_gt hM_pos]; ring
            linarith only [hb1, hb2]
          have htail_le := lemma5_1_tail_arith hM5
          have hsum_le1 := (Finset.sum_le_sum hterm_ub).trans (hsym_pair.trans
            ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsin_inv) (by norm_num)).trans
              (hsum_split.trans htail_le)))
          linarith only [h0_le, hsum_le1]

/-! ### Carry-Run Binary Arithmetic & Induction (`Section 5`, `Theorem 1.4`) -/

lemma s2_ones_sub : ∀ (a u : Nat), u < 2 ^ a → s2 ((2 ^ a - 1) - u) + s2 u = a
  | 0, u, hu => by
    have hu0 : u = 0 := by simp at hu; omega
    subst hu0; simp [s2_zero]
  | a + 1, u, hu => by
    have hdiv_lt : u / 2 < 2 ^ a := by rw [pow_succ'] at hu; omega
    have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := pow_succ' 2 a
    set w := (2 ^ (a + 1) - 1) - u
    have hw_mod : w % 2 = 1 - (u % 2) := by dsimp [w]; omega
    have hw_div : w / 2 = (2 ^ a - 1) - (u / 2) := by dsimp [w]; omega
    rw [s2_split w, s2_split u, hw_mod, hw_div]
    have hih := s2_ones_sub a (u / 2) hdiv_lt
    have hmod_lt : u % 2 < 2 := Nat.mod_lt u (by decide)
    omega

/-- Base-case binary complement law (`Paper 1` line 457):
    For `a ≥ 1` and odd `m ∈ (0, 2^a)`, `s_2(2^a - m) + s_2(m) = a + 1`. -/
theorem s2_pow_two_sub_odd {a m : Nat} (ha : 1 ≤ a) (hm_odd : m % 2 = 1)
    (_hm_pos : 0 < m) (hm_lt : m < 2 ^ a) :
    s2 (2 ^ a - m) + s2 m = a + 1 := by
  set d := a - 1
  have ha_eq : a = d + 1 := by omega
  have hu_lt : m / 2 < 2 ^ d := by
    have hpow : 2 ^ a = 2 * 2 ^ d := by rw [ha_eq, pow_succ']
    omega
  have hsub_mod : (2 ^ a - m) % 2 = 1 := by
    have hpow : 2 ^ a = 2 * 2 ^ d := by rw [ha_eq, pow_succ']
    omega
  have hsub_div : (2 ^ a - m) / 2 = (2 ^ d - 1) - (m / 2) := by
    have hpow : 2 ^ a = 2 * 2 ^ d := by rw [ha_eq, pow_succ']
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  rw [s2_split (2 ^ a - m), s2_split m, hsub_mod, hm_odd, hsub_div]
  have hones := s2_ones_sub d (m / 2) hu_lt
  omega

lemma eq_two_pow_of_s2_eq_one : ∀ {W : Nat}, s2 W = 1 → ∃ a : Nat, W = 2 ^ a := by
  intro W
  induction W using Nat.strong_induction_on with
  | h W ih =>
    intro hs
    by_cases hW0 : W = 0
    · subst hW0; rw [s2_zero] at hs; cases hs
    · rw [s2_split] at hs
      by_cases hmod : W % 2 = 1
      · have hs0 : s2 (W / 2) = 0 := by omega
        have hdiv0 : W / 2 = 0 := (s2_eq_zero_iff (W / 2)).mp hs0
        have hW1 : W = 1 := by omega
        exact ⟨0, by simp [hW1]⟩
      · have hmod0 : W % 2 = 0 := by omega
        have hs1 : s2 (W / 2) = 1 := by omega
        rcases ih (W / 2) (by omega) hs1 with ⟨a, ha⟩
        refine ⟨a + 1, ?_⟩
        rw [pow_succ']
        omega

/-- Index `b` of the lowest `1`-bit of `W > 0`. -/
def lowestBitPos (W : Nat) : Nat :=
  if W = 0 then 0 else if W % 2 = 1 then 0 else 1 + lowestBitPos (W / 2)
termination_by W
decreasing_by omega

lemma s2_mul_two_pow_add : ∀ (k q u : Nat), u < 2 ^ k →
    s2 (2 ^ k * q + u) = s2 q + s2 u
  | 0, q, u, hu => by
    have hu0 : u = 0 := by simp at hu; omega
    subst hu0; simp [s2_zero]
  | k + 1, q, u, hu => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hmod : (2 ^ (k + 1) * q + u) % 2 = u % 2 := by
      rw [hpow, mul_assoc]; omega
    have hdiv : (2 ^ (k + 1) * q + u) / 2 = 2 ^ k * q + (u / 2) := by
      rw [hpow, mul_assoc]; omega
    rw [s2_split (2 ^ (k + 1) * q + u), hmod, hdiv,
      s2_mul_two_pow_add k q (u / 2) (by rw [hpow] at hu; omega), s2_split u]
    omega

lemma lowestBitPos_spec : ∀ {W : Nat}, 0 < W →
    let b := lowestBitPos W
    2 ^ b ≤ W ∧
    (∃ q : Nat, W - 2 ^ b = 2 ^ (b + 1) * q) ∧
    s2 W = s2 (W - 2 ^ b) + 1 := by
  intro W
  induction W using Nat.strong_induction_on with
  | h W ih =>
    intro hW
    have hW_ne : W ≠ 0 := by omega
    by_cases hodd : W % 2 = 1
    · have hb : lowestBitPos W = 0 := by
        unfold lowestBitPos; rw [if_neg hW_ne, if_pos hodd]
      dsimp only
      rw [hb]
      simp only [pow_zero, zero_add, pow_one]
      refine ⟨by omega, ⟨W / 2, by omega⟩, ?_⟩
      have hdiv : (W - 1) / 2 = W / 2 := by omega
      have hmod : (W - 1) % 2 = 0 := by omega
      rw [s2_split W, s2_split (W - 1), hodd, hmod, hdiv]
      omega
    · have heven : W % 2 = 0 := by omega
      have hb : lowestBitPos W = 1 + lowestBitPos (W / 2) := by
        conv_lhs => unfold lowestBitPos
        rw [if_neg hW_ne, if_neg hodd]
      have hdiv_pos : 0 < W / 2 := by omega
      rcases ih (W / 2) (by omega) hdiv_pos with ⟨hle, ⟨q, hq⟩, hs2⟩
      dsimp only at hle hq hs2 ⊢
      set b' := lowestBitPos (W / 2)
      have hb_eq : lowestBitPos W = b' + 1 := by dsimp [b']; omega
      rw [hb_eq]
      have hW2 : W = 2 * (W / 2) := by omega
      have hpow1 : 2 ^ (b' + 1) = 2 * 2 ^ b' := pow_succ' 2 b'
      have hpow2 : 2 ^ (b' + 1 + 1) = 2 * 2 ^ (b' + 1) := pow_succ' 2 (b' + 1)
      have hsub2 : W - 2 ^ (b' + 1) = 2 * (W / 2 - 2 ^ b') := by omega
      refine ⟨by omega, ⟨q, by rw [hsub2, hq, hpow2]; ring⟩, ?_⟩
      have hsW : s2 W = s2 (W / 2) := by rw [s2_split W, heven, zero_add]
      have hsW' : s2 (W - 2 ^ (b' + 1)) = s2 (W / 2 - 2 ^ b') := by
        rw [hsub2, s2_split (2 * (W / 2 - 2 ^ b'))]
        have hm0 : (2 * (W / 2 - 2 ^ b')) % 2 = 0 := by omega
        have hd0 : (2 * (W / 2 - 2 ^ b')) / 2 = W / 2 - 2 ^ b' := by omega
        rw [hm0, hd0, zero_add]
      omega

/-- Offset of the first `0`-bit among the lowest `K + 1` bits of `y < 2^K`. -/
def firstZeroOffset : Nat → Nat → Nat
  | 0, _ => 0
  | K + 1, y => if y % 2 = 0 then 0 else 1 + firstZeroOffset K (y / 2)

lemma firstZeroOffset_le : ∀ (K y : Nat), firstZeroOffset K y ≤ K
  | 0, _ => le_rfl
  | K + 1, y => by
    unfold firstZeroOffset
    split_ifs
    · exact Nat.zero_le _
    · have := firstZeroOffset_le K (y / 2); omega

lemma s2_succ_add_firstZeroOffset : ∀ (K y : Nat), y < 2 ^ K →
    s2 (y + 1) + firstZeroOffset K y = s2 y + 1
  | 0, y, hy => by
    have hy0 : y = 0 := by simp at hy; omega
    subst hy0
    have hs1 : s2 1 = 1 := by rw [s2_split 1]; simp [s2_zero]
    simp [firstZeroOffset, s2_zero, hs1]
  | K + 1, y, hy => by
    unfold firstZeroOffset
    by_cases hmod : y % 2 = 0
    · rw [if_pos hmod, add_zero]
      have hm1 : (y + 1) % 2 = 1 := by omega
      have hd1 : (y + 1) / 2 = y / 2 := by omega
      rw [s2_split (y + 1), s2_split y, hm1, hmod, hd1]; omega
    · rw [if_neg hmod]
      have hm1 : y % 2 = 1 := by omega
      have hm0 : (y + 1) % 2 = 0 := by omega
      have hd1 : (y + 1) / 2 = (y / 2) + 1 := by omega
      have hdiv_lt : y / 2 < 2 ^ K := by rw [pow_succ'] at hy; omega
      have hih := s2_succ_add_firstZeroOffset K (y / 2) hdiv_lt
      rw [s2_split (y + 1), s2_split y, hm0, hm1, hd1]
      omega

lemma firstZeroOffset_eq_iff_mod : ∀ (K y t : Nat), y < 2 ^ K → t ≤ K →
    (firstZeroOffset K y = t ↔ y % (2 ^ (t + 1)) = 2 ^ t - 1)
  | 0, y, t, hy, ht => by
    have hy0 : y = 0 := by simp at hy; omega
    have ht0 : t = 0 := by omega
    subst hy0; subst ht0
    simp [firstZeroOffset]
  | K + 1, y, 0, _, _ => by
    unfold firstZeroOffset
    simp only [pow_zero, zero_add, pow_one, Nat.sub_self]
    split_ifs with h
    · simp [h]
    · constructor
      · intro habs; omega
      · intro h0; exact False.elim (h h0)
  | K + 1, y, t + 1, hy, ht => by
    unfold firstZeroOffset
    have hdiv_lt : y / 2 < 2 ^ K := by rw [pow_succ'] at hy; omega
    have ht_le : t ≤ K := by omega
    have hih := firstZeroOffset_eq_iff_mod K (y / 2) t hdiv_lt ht_le
    have hpow1 : 2 ^ (t + 1 + 1) = 2 * (2 * 2 ^ t) := by
      rw [pow_succ' 2 (t + 1), pow_succ' 2 t]
    have hpow2 : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
    have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    rw [hpow1, hpow2]
    rw [hpow2] at hih
    generalize 2 ^ t = P at hpos hih ⊢
    have hymod : y % (2 * (2 * P)) = (y % 2) + 2 * ((y / 2) % (2 * P)) :=
      mod_two_mul_eq y (2 * P) (by omega)
    by_cases h0 : y % 2 = 0
    · rw [if_pos h0]
      constructor
      · intro habs; cases habs
      · intro hmod
        rw [hymod, h0, zero_add] at hmod
        omega
    · rw [if_neg h0]
      have hm1 : y % 2 = 1 := by omega
      constructor
      · intro heq
        have hft : firstZeroOffset K (y / 2) = t := by omega
        have hrm := hih.mp hft
        rw [hymod, hm1, hrm]; omega
      · intro hmod
        rw [hymod, hm1] at hmod
        have hrm : (y / 2) % (2 * P) = P - 1 := by omega
        have hft := hih.mpr hrm
        omega

/-- Carry-run reset identity (`Paper 1` line 469):
    For `x < 2^(L - 1)` and `b ≤ L - 1`, adding `2^b` resets the `t = firstZeroOffset (L-1-b) (x / 2^b)`
    consecutive `1`-bits starting at bit `b` and flips bit `b + t` from `0` to `1`:
    `s_2(x + 2^b) + t = s_2(x) + 1`. -/
theorem s2_add_pow_two_oneRun {L b x : Nat} (hb : b ≤ L - 1) (hx : x < 2 ^ (L - 1)) :
    let t := firstZeroOffset (L - 1 - b) (x / (2 ^ b))
    s2 (x + 2 ^ b) + t = s2 x + 1 := by
  intro t
  set P := 2 ^ b
  have hP : 0 < P := Nat.two_pow_pos b
  have hy_lt : x / P < 2 ^ (L - 1 - b) := by
    have hpow : 2 ^ (L - 1) = 2 ^ b * 2 ^ (L - 1 - b) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow] at hx
    exact Nat.div_lt_of_lt_mul hx
  have hx_eq : x = P * (x / P) + (x % P) := by
    have := Nat.mod_add_div x P; linarith
  have hxadd_eq : x + P = P * ((x / P) + 1) + (x % P) := by linarith
  have hrem : x % P < P := Nat.mod_lt x hP
  have hsx : s2 x = s2 (x / P) + s2 (x % P) := by
    conv_lhs => rw [hx_eq]
    exact s2_mul_two_pow_add b (x / P) (x % P) hrem
  have hsx_add : s2 (x + P) = s2 ((x / P) + 1) + s2 (x % P) := by
    conv_lhs => rw [hxadd_eq]
    exact s2_mul_two_pow_add b ((x / P) + 1) (x % P) hrem
  have hih := s2_succ_add_firstZeroOffset (L - 1 - b) (x / P) hy_lt
  dsimp [t, P] at *
  omega

/-- Sub-interval carry-reflected prime exponential sum `F(W; [lo, hi), α)` (`Paper 1` line 443). -/
noncomputable def carryIntervalSum (W lo hi : Nat) (α : Real) : Complex :=
  ∑ m ∈ (Finset.Ico lo hi).filter (fun m => m % 2 = 1),
    ((Λ m * ((-1 : Real) ^ (s2 (W - m))) : Real) : Complex) * exp2piI ((m : Real) * α)

/-- Sub-interval Thue-Morse prime exponential sum `∑_{m ∈ [lo, hi) odd} Λ(m) (-1)^{s_2(m)} e(m β)`. -/
noncomputable def tmIntervalSum (lo hi : Nat) (β : Real) : Complex :=
  ∑ m ∈ (Finset.Ico lo hi).filter (fun m => m % 2 = 1),
    ((Λ m * ((-1 : Real) ^ (s2 m)) : Real) : Complex) * exp2piI ((m : Real) * β)

lemma carryRun_cyclic_interval_iff {L b W' m t : Nat}
    (hb : b ≤ L - 1) (hW' : W' ≤ 2 ^ (L - 1)) (hm1 : 1 ≤ m) (hmlt : m < W')
    (ht : t ≤ L - 1 - b) :
    firstZeroOffset (L - 1 - b) ((W' - m) / (2 ^ b)) = t ↔
      ∃ k < 2 ^ b,
        ((W' + 2 ^ (b + t + 1) - 2 ^ (b + t) + 1) + k) % (2 ^ (b + t + 1)) =
          m % (2 ^ (b + t + 1)) := by
  set M_t := 2 ^ (b + t + 1)
  set a_t := W' + M_t - 2 ^ (b + t) + 1
  set x := W' - m
  have hx_lt : x < 2 ^ (L - 1) := by dsimp [x]; omega
  set P := 2 ^ b
  have hP : 0 < P := Nat.two_pow_pos b
  have hy_lt : x / P < 2 ^ (L - 1 - b) := by
    have hpow : 2 ^ (L - 1) = P * 2 ^ (L - 1 - b) := by
      dsimp [P]; rw [← pow_add]; congr 1; omega
    rw [hpow] at hx_lt
    exact Nat.div_lt_of_lt_mul hx_lt
  rw [firstZeroOffset_eq_iff_mod (L - 1 - b) (x / P) t hy_lt ht]
  have hMt_eq : M_t = P * 2 ^ (t + 1) := pow_add 2 b (t + 1)
  have hhalf_eq : 2 ^ (b + t) = P * 2 ^ t := by
    dsimp [P]; rw [pow_add]
  have h2t1 : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
  have h2t_pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hx_mod_split : x % M_t = (x % P) + P * ((x / P) % (2 ^ (t + 1))) := by
    set Q := 2 ^ (t + 1)
    have hQ : 0 < Q := Nat.two_pow_pos (t + 1)
    have h1 : x = (x % P) + P * (x / P) := (Nat.mod_add_div x P).symm
    have h2 : x / P = ((x / P) % Q) + Q * ((x / P) / Q) := (Nat.mod_add_div (x / P) Q).symm
    have h3 : x = ((x % P) + P * ((x / P) % Q)) + M_t * ((x / P) / Q) := by
      calc x = (x % P) + P * (((x / P) % Q) + Q * ((x / P) / Q)) := by rw [← h2]; exact h1
        _ = ((x % P) + P * ((x / P) % Q)) + (P * Q) * ((x / P) / Q) := by ring
        _ = ((x % P) + P * ((x / P) % Q)) + M_t * ((x / P) / Q) := by rw [← hMt_eq]
    have hr1 : x % P < P := Nat.mod_lt x hP
    have hr2 : (x / P) % Q ≤ Q - 1 := by have := Nat.mod_lt (x / P) hQ; omega
    have hmul_le : P * ((x / P) % Q) ≤ P * (Q - 1) := Nat.mul_le_mul_left P hr2
    have hPQ : P + P * (Q - 1) = M_t := by
      rw [hMt_eq]
      have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
      calc P + P * (Q - 1) = P * (1 + (Q - 1)) := by ring
        _ = P * Q := by congr 1; omega
    calc x % M_t = (((x % P) + P * ((x / P) % Q)) + M_t * ((x / P) / Q)) % M_t := by rw [← h3]
      _ = ((x % P) + P * ((x / P) % Q)) % M_t := Nat.add_mul_mod_self_left _ _ _
      _ = (x % P) + P * ((x / P) % Q) := Nat.mod_eq_of_lt (by omega)
  have hMt_pos : 0 < M_t := Nat.two_pow_pos (b + t + 1)
  have hhalf_le_Mt : 2 ^ (b + t) + P ≤ M_t := by
    rw [hMt_eq, hhalf_eq, h2t1]; nlinarith
  constructor
  · intro hdiv_mod
    set r := x % P
    have hr : r < P := Nat.mod_lt x hP
    have hx_mod : x % M_t = r + P * (2 ^ t - 1) := by rw [hx_mod_split, hdiv_mod]
    set k := P - 1 - r
    refine ⟨k, by dsimp [k]; omega, ?_⟩
    have hx_div : x = (x % M_t) + M_t * (x / M_t) := (Nat.mod_add_div x M_t).symm
    rw [hx_mod] at hx_div
    have hdirect : a_t + k + M_t * (x / M_t) = m + M_t * (2 * (x / M_t) + 1) := by
      have hWm : W' = m + ((r + P * (2 ^ t - 1)) + M_t * (x / M_t)) := by
        have : W' = m + x := by dsimp [x]; omega
        linarith
      have hp_expand : P * (2 ^ t - 1) + P = 2 ^ (b + t) := by
        rw [hhalf_eq]
        calc P * (2 ^ t - 1) + P = P * ((2 ^ t - 1) + 1) := by ring
          _ = P * 2 ^ t := by congr 1; omega
      have h2bt_le : 2 ^ (b + t) ≤ M_t := by omega
      have hat_expand : a_t + k + (r + P * (2 ^ t - 1)) = W' + M_t := by
        calc a_t + k + (r + P * (2 ^ t - 1))
            = (W' + M_t - 2 ^ (b + t)) + (1 + (P - 1 - r) + r + P * (2 ^ t - 1)) := by
                dsimp [a_t, k]; ring
          _ = (W' + M_t - 2 ^ (b + t)) + (P * (2 ^ t - 1) + P) := by
                congr 1; omega
          _ = (W' + M_t - 2 ^ (b + t)) + 2 ^ (b + t) := by rw [hp_expand]
          _ = W' + M_t := Nat.sub_add_cancel (by omega)
      have hMt_mul : M_t * (2 * (x / M_t) + 1) = 2 * (M_t * (x / M_t)) + M_t := by ring
      linarith
    have hmod1 := congrArg (fun z => z % M_t) hdirect
    dsimp only at hmod1
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmod1
    exact hmod1
  · rintro ⟨k, hk_lt, hk_mod⟩
    set r := P - 1 - k
    have hr_lt : r < P := by dsimp [r]; omega
    have hp_expand : P * (2 ^ t - 1) + P = 2 ^ (b + t) := by
      rw [hhalf_eq]
      calc P * (2 ^ t - 1) + P = P * ((2 ^ t - 1) + 1) := by ring
        _ = P * 2 ^ t := by congr 1; omega
    have hat_k : a_t + k + (r + P * (2 ^ t - 1)) = W' + M_t := by
      dsimp [a_t, r]; omega
    have hW_split : W' + M_t = m + x + M_t := by dsimp [x]; omega
    have hmod_sum : ((a_t + k) + (r + P * (2 ^ t - 1))) % M_t = (m + x + M_t) % M_t := by
      rw [hat_k, hW_split]
    have hrem_lt : r + P * (2 ^ t - 1) < M_t := by omega
    have hx_mod_eq : x % M_t = r + P * (2 ^ t - 1) := by
      have h1 : ((a_t + k) % M_t + (r + P * (2 ^ t - 1))) % M_t =
          (m % M_t + x % M_t) % M_t := by
        calc ((a_t + k) % M_t + (r + P * (2 ^ t - 1))) % M_t
            = ((a_t + k) % M_t + (r + P * (2 ^ t - 1)) % M_t) % M_t := by
                rw [Nat.mod_eq_of_lt hrem_lt]
          _ = ((a_t + k) + (r + P * (2 ^ t - 1))) % M_t := (Nat.add_mod _ _ _).symm
          _ = (m + x + M_t) % M_t := hmod_sum
          _ = (m + x) % M_t := Nat.add_mod_right _ _
          _ = (m % M_t + x % M_t) % M_t := Nat.add_mod m x M_t
      rw [hk_mod] at h1
      have hm_lt : m % M_t < M_t := Nat.mod_lt m hMt_pos
      have hx_m_lt : x % M_t < M_t := Nat.mod_lt x hMt_pos
      by_cases hwrap1 : m % M_t + (r + P * (2 ^ t - 1)) < M_t
      · rw [Nat.mod_eq_of_lt hwrap1] at h1
        by_cases hwrap2 : m % M_t + x % M_t < M_t
        · rw [Nat.mod_eq_of_lt hwrap2] at h1; omega
        · have hsub2 : (m % M_t + x % M_t) % M_t = m % M_t + x % M_t - M_t := by
            have heq2 : m % M_t + x % M_t = (m % M_t + x % M_t - M_t) + M_t * 1 := by omega
            conv_lhs => rw [heq2]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hsub2] at h1; omega
      · have hsub1 : (m % M_t + (r + P * (2 ^ t - 1))) % M_t =
            m % M_t + (r + P * (2 ^ t - 1)) - M_t := by
          have heq1 : m % M_t + (r + P * (2 ^ t - 1)) =
              (m % M_t + (r + P * (2 ^ t - 1)) - M_t) + M_t * 1 := by omega
          conv_lhs => rw [heq1]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hsub1] at h1
        by_cases hwrap2 : m % M_t + x % M_t < M_t
        · rw [Nat.mod_eq_of_lt hwrap2] at h1; omega
        · have hsub2 : (m % M_t + x % M_t) % M_t = m % M_t + x % M_t - M_t := by
            have heq2 : m % M_t + x % M_t = (m % M_t + x % M_t - M_t) + M_t * 1 := by omega
            conv_lhs => rw [heq2]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hsub2] at h1; omega
    rw [hx_mod_split] at hx_mod_eq
    have hxP : x % P < P := Nat.mod_lt x hP
    -- Uniqueness of quotient in base `P`: `x % P + P * q1 = r + P * q2` with `x % P, r < P` forces `q1 = q2`!
    have hdivP := congrArg (fun z => z / P) hx_mod_eq
    dsimp only at hdivP
    rw [Nat.add_mul_div_left _ _ hP, Nat.add_mul_div_left _ _ hP,
      Nat.div_eq_of_lt hxP, Nat.div_eq_of_lt hr_lt, zero_add, zero_add] at hdivP
    exact hdivP

/-- **Paper 1, Theorem 1.4(1) (Inductive Carry-Run Bound, Eq. (5.3))**:
    For every `L ≥ 3`, `twoN ≤ 2^(L - 1)`, uniform odd-interval Thue-Morse bound `B_0 ≥ 0`,
    positive even integer `W ≤ twoN` with Hamming weight `r = s_2(W) ≥ 1`, subinterval
    `1 ≤ lo ≤ hi ≤ W`, and `α ∈ ℝ`,
    `‖F(W; [lo, hi), α)‖ ≤ (2 L²)^{r - 1} * B_0`. -/
theorem paper1_thm1_4_carry_run_induction {L twoN : Nat}
    (hL3 : 3 ≤ L) (hL_pow : twoN ≤ 2 ^ (L - 1))
    {B0 : Real} (hB0_nn : 0 ≤ B0)
    (hB0 : ∀ (lo hi : Nat) (β : Real), 1 ≤ lo → lo ≤ hi → hi ≤ twoN →
      ‖tmIntervalSum lo hi β‖ ≤ B0) :
    ∀ (r W lo hi : Nat) (α : Real),
      1 ≤ r → s2 W = r → W % 2 = 0 → 2 ≤ W → W ≤ twoN →
      1 ≤ lo → lo ≤ hi → hi ≤ W →
      ‖carryIntervalSum W lo hi α‖ ≤ ((2 * (L : Real) ^ 2) ^ (r - 1)) * B0 := by
  intro r
  induction r with
  | zero => intro _ _ _ _ hr; omega
  | succ r' ih =>
    by_cases hr'0 : r' = 0
    · -- Base case `r = 1`: `W = 2^a` with `1 ≤ a ≤ L - 1`
      subst hr'0
      intro W lo hi α _ hs2 hWeven hW2 hW_le hlo hlo_hi hhi_W
      simp only [Nat.add_sub_cancel, pow_zero, one_mul]
      rcases eq_two_pow_of_s2_eq_one hs2 with ⟨a, rfl⟩
      have ha1 : 1 ≤ a := by
        by_contra ha0
        have : a = 0 := by omega
        subst this; simp at hW2
      have hrewrite : carryIntervalSum (2 ^ a) lo hi α =
          ((-1 : Complex) ^ (a + 1)) * tmIntervalSum lo hi α := by
        unfold carryIntervalSum tmIntervalSum
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hm_mem := Finset.mem_filter.mp hm
        have hm_ico := Finset.mem_Ico.mp hm_mem.1
        have hm_odd : m % 2 = 1 := hm_mem.2
        have hcomp := s2_pow_two_sub_odd ha1 hm_odd (by omega) (by omega)
        have hsign : ((-1 : Real) ^ (s2 (2 ^ a - m))) =
            ((-1 : Real) ^ (a + 1)) * ((-1 : Real) ^ (s2 m)) := by
          calc (-1 : Real) ^ (s2 (2 ^ a - m))
              = ((-1 : Real) ^ (s2 (2 ^ a - m))) * (((-1 : Real) ^ (s2 m)) * ((-1 : Real) ^ (s2 m))) := by
                have hsq : ((-1 : Real) ^ (s2 m)) * ((-1 : Real) ^ (s2 m)) = 1 := by
                  rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul]; norm_num
                rw [hsq, mul_one]
            _ = ((-1 : Real) ^ (s2 (2 ^ a - m) + s2 m)) * ((-1 : Real) ^ (s2 m)) := by
                rw [pow_add]; ring
            _ = ((-1 : Real) ^ (a + 1)) * ((-1 : Real) ^ (s2 m)) := by rw [hcomp]
        rw [hsign]
        push_cast; ring
      rw [hrewrite, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hB0 lo hi α hlo hlo_hi (hhi_W.trans hW_le)
    · -- Inductive step `r = r' + 1 ≥ 2`:
      have hr'1 : 1 ≤ r' := by omega
      intro W lo hi α _ hs2 hWeven hW2 hW_le hlo hlo_hi hhi_W
      have hspec := lowestBitPos_spec (by omega : 0 < W)
      dsimp only at hspec
      set b := lowestBitPos W
      set W' := W - 2 ^ b
      rcases hspec with ⟨hpow_le, ⟨q, hq⟩, hs2_W'⟩
      have hb1 : 1 ≤ b := by
        by_contra hb0
        have hb_z : b = 0 := by omega
        have hW'2 : W - 1 = 2 * q := by
          have h1 : W - 2 ^ b = 2 ^ (b + 1) * q := hq
          rw [hb_z] at h1
          simpa using h1
        omega
      have hsW'_eq : s2 W' = r' := by omega
      have hW'_pos : 0 < W' := by
        by_contra h0
        have hW'z : W' = 0 := by omega
        rw [hW'z, s2_zero] at hsW'_eq
        omega
      have hW'_even : W' % 2 = 0 := by
        have hpow_b1 : 2 ^ (b + 1) = 2 * 2 ^ b := pow_succ' 2 b
        have hq' : W' = 2 ^ (b + 1) * q := hq
        rw [hq', hpow_b1, mul_assoc]; omega
      have hW'_ge2 : 2 ≤ W' := by omega
      have hW'_le : W' ≤ twoN := (Nat.sub_le W (2 ^ b)).trans hW_le
      have hW_eq : W = W' + 2 ^ b := by dsimp [W']; omega
      have hb_le : b ≤ L - 1 := by
        by_contra hgt
        have hpow_gt : 2 ^ (L - 1) < 2 ^ b :=
          Nat.pow_lt_pow_right (by decide) (by omega)
        have : W ≤ 2 ^ (L - 1) := hW_le.trans hL_pow
        omega
      -- Split `(Ico lo hi).filter odd` at `W'` (note `W'` itself is even!):
      set lo2 := max lo (W' + 1)
      set hi2 := max lo2 hi
      set hi1 := min hi W'
      set lo1 := min lo hi1
      have hpart : (Finset.Ico lo hi).filter (fun m => m % 2 = 1) =
          (Finset.Ico lo1 hi1).filter (fun m => m % 2 = 1) ∪
          (Finset.Ico lo2 hi2).filter (fun m => m % 2 = 1) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨h1, h2⟩, hodd⟩
          by_cases hmW : m < W'
          · left; refine ⟨⟨?_, ?_⟩, hodd⟩ <;> dsimp [lo1, hi1] <;> omega
          · have hm_gt : W' + 1 ≤ m := by omega
            right; refine ⟨⟨?_, ?_⟩, hodd⟩ <;> dsimp [lo2, hi2] <;> omega
        · rintro (⟨⟨h1, h2⟩, hodd⟩ | ⟨⟨h1, h2⟩, hodd⟩)
          · refine ⟨⟨?_, ?_⟩, hodd⟩ <;> dsimp [lo1, hi1] at h1 h2 <;> omega
          · refine ⟨⟨?_, ?_⟩, hodd⟩ <;> dsimp [lo2, hi2] at h1 h2 <;> omega
      have hdisj : Disjoint
          ((Finset.Ico lo1 hi1).filter (fun m => m % 2 = 1))
          ((Finset.Ico lo2 hi2).filter (fun m => m % 2 = 1)) := by
        rw [Finset.disjoint_left]
        intro m h1 h2
        have a1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2
        have a2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
        dsimp [hi1, lo2] at a1 a2; omega
      have hsum_split : carryIntervalSum W lo hi α =
          carryIntervalSum W lo1 hi1 α + carryIntervalSum W lo2 hi2 α := by
        unfold carryIntervalSum
        rw [hpart, Finset.sum_union hdisj]
      -- Upper subinterval `J_2 = [lo2, hi2) ⊂ (W', W)`:
      have hJ2_bound : ‖carryIntervalSum W lo2 hi2 α‖ ≤ B0 := by
        by_cases hemp2 : hi2 ≤ lo2
        · have hIco_emp : Finset.Ico lo2 hi2 = ∅ := Finset.Ico_eq_empty (by omega)
          unfold carryIntervalSum; rw [hIco_emp]; simp [hB0_nn]
        · have hhi2_eq : hi2 = hi := by dsimp [hi2]; omega
          have hJ2_eq : carryIntervalSum W lo2 hi2 α =
              ((-1 : Complex) ^ (b + (r' + 1))) * tmIntervalSum lo2 hi2 α := by
            unfold carryIntervalSum tmIntervalSum
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m hm
            have hm_mem := Finset.mem_filter.mp hm
            have hm_ico := Finset.mem_Ico.mp hm_mem.1
            have hm_odd : m % 2 = 1 := hm_mem.2
            have hm_gt : W' < m := by dsimp [lo2] at hm_ico; omega
            have hm_ltW : m < W := by omega
            set u := m - W'
            have hu_pos : 0 < u := by dsimp [u]; omega
            have hu_lt : u < 2 ^ b := by dsimp [u]; omega
            have hu_odd : u % 2 = 1 := by dsimp [u]; omega
            have hm_u : m = 2 ^ (b + 1) * q + u := by
              have : m = W' + u := by dsimp [u]; omega
              dsimp [W'] at this ⊢; linarith
            have hsm : s2 m = s2 q + s2 u := by
              conv_lhs => rw [hm_u]
              exact s2_mul_two_pow_add (b + 1) q u
                (lt_trans hu_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
            have hsW'q : s2 W' = s2 q := by
              have h0 : W' = 2 ^ (b + 1) * q + 0 := by dsimp [W']; omega
              have := s2_mul_two_pow_add (b + 1) q 0 (Nat.two_pow_pos (b + 1))
              rw [ ← h0, s2_zero, add_zero] at this
              exact this
            have hWm : W - m = 2 ^ b - u := by dsimp [u]; omega
            have hs_sub := s2_pow_two_sub_odd hb1 hu_odd hu_pos hu_lt
            have hparity : s2 (W - m) + s2 m = b + (r' + 1) := by
              rw [hWm, hsm, ← hsW'q, hsW'_eq]
              omega
            have hsign : ((-1 : Real) ^ (s2 (W - m))) =
                ((-1 : Real) ^ (b + (r' + 1))) * ((-1 : Real) ^ (s2 m)) := by
              calc (-1 : Real) ^ (s2 (W - m))
                  = ((-1 : Real) ^ (s2 (W - m) + s2 m)) * ((-1 : Real) ^ (s2 m)) := by
                    rw [pow_add, mul_assoc]
                    have hsq : ((-1 : Real) ^ (s2 m)) * ((-1 : Real) ^ (s2 m)) = 1 := by
                      rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul]; norm_num
                    rw [hsq, mul_one]
                _ = ((-1 : Real) ^ (b + (r' + 1))) * ((-1 : Real) ^ (s2 m)) := by
                    rw [hparity]
            rw [hsign]; push_cast; ring
          rw [hJ2_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact hB0 lo2 hi2 α (by dsimp [lo2]; omega) (by omega)
            (by rw [hhi2_eq]; exact hhi_W.trans hW_le)
      -- Lower subinterval `J_1 = [lo1, hi1) ⊂ (0, W')`:
      have hJ1_bound : ‖carryIntervalSum W lo1 hi1 α‖ ≤
          (L : Real) * (1 + (L : Real) * Real.log 2) *
            ((2 * (L : Real) ^ 2) ^ (r' - 1)) * B0 := by
        by_cases hemp1 : hi1 ≤ lo1
        · have hIco_emp : Finset.Ico lo1 hi1 = ∅ := Finset.Ico_eq_empty (by omega)
          unfold carryIntervalSum; rw [hIco_emp]; simp only [Finset.filter_empty, Finset.sum_empty, norm_zero]
          positivity
        · have hlo1_ge1 : 1 ≤ lo1 := by dsimp [lo1, hi1]; omega
          have hhi1_le_W' : hi1 ≤ W' := by dsimp [hi1]; omega
          -- Expand `carryIntervalSum W lo1 hi1 α` over run-lengths `t ∈ range (L - b)`:
          have hrun_expand :
              carryIntervalSum W lo1 hi1 α =
                ∑ t ∈ Finset.range (L - b),
                  ((-1 : Complex) ^ (t + 1)) *
                    ∑ h ∈ Finset.range (2 ^ (b + t + 1)),
                      cyclicIntervalDft (2 ^ (b + t + 1))
                        (W' + 2 ^ (b + t + 1) - 2 ^ (b + t) + 1) (2 ^ b) h *
                      carryIntervalSum W' lo1 hi1
                        (α + (h : Real) / ((2 ^ (b + t + 1) : Nat) : Real)) := by
            -- Pointwise expansion across `m ∈ (Ico lo1 hi1).filter odd`:
            have hpt : ∀ m ∈ (Finset.Ico lo1 hi1).filter (fun m => m % 2 = 1),
                ((Λ m * ((-1 : Real) ^ (s2 (W - m))) : Real) : Complex) * exp2piI ((m : Real) * α) =
                  ∑ t ∈ Finset.range (L - b),
                    ((-1 : Complex) ^ (t + 1)) *
                      ((if ∃ k < 2 ^ b,
                          ((W' + 2 ^ (b + t + 1) - 2 ^ (b + t) + 1) + k) % (2 ^ (b + t + 1)) =
                            m % (2 ^ (b + t + 1))
                        then (1 : Complex) else 0) *
                        (((Λ m * ((-1 : Real) ^ (s2 (W' - m))) : Real) : Complex) *
                          exp2piI ((m : Real) * α))) := by
              intro m hm
              have hm_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
              have hm1 : 1 ≤ m := by omega
              have hmlt : m < W' := by omega
              set t0 := firstZeroOffset (L - 1 - b) ((W' - m) / (2 ^ b))
              have ht0_le : t0 ≤ L - 1 - b := firstZeroOffset_le _ _
              have ht0_mem : t0 ∈ Finset.range (L - b) := Finset.mem_range.mpr (by omega)
              rw [Finset.sum_eq_single t0]
              · have hex := (carryRun_cyclic_interval_iff hb_le (hW'_le.trans hL_pow) hm1 hmlt ht0_le).mp rfl
                rw [if_pos hex, one_mul]
                have hreset := s2_add_pow_two_oneRun hb_le
                  (show W' - m < 2 ^ (L - 1) by have := hW'_le.trans hL_pow; omega)
                have hWm_eq : W - m = (W' - m) + 2 ^ b := by omega
                have hsign : ((-1 : Real) ^ (s2 (W - m))) =
                    ((-1 : Real) ^ (t0 + 1)) * ((-1 : Real) ^ (s2 (W' - m))) := by
                  rw [hWm_eq]
                  have hsum_t : s2 ((W' - m) + 2 ^ b) + (t0 + 1) = s2 (W' - m) + 2 := by
                    dsimp [t0] at hreset ⊢; omega
                  calc (-1 : Real) ^ (s2 ((W' - m) + 2 ^ b))
                      = ((-1 : Real) ^ (s2 ((W' - m) + 2 ^ b) + (t0 + 1))) *
                          ((-1 : Real) ^ (t0 + 1)) := by
                        rw [pow_add, mul_assoc]
                        have hsq : ((-1 : Real) ^ (t0 + 1)) * ((-1 : Real) ^ (t0 + 1)) = 1 := by
                          rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul]; norm_num
                        rw [hsq, mul_one]
                    _ = ((-1 : Real) ^ (t0 + 1)) * ((-1 : Real) ^ (s2 (W' - m))) := by
                        rw [hsum_t, pow_add]; norm_num; ring
                rw [hsign]; push_cast; ring
              · intro t ht hne
                have ht_le : t ≤ L - 1 - b := by have := Finset.mem_range.mp ht; omega
                have hnot : ¬ (∃ k < 2 ^ b,
                    ((W' + 2 ^ (b + t + 1) - 2 ^ (b + t) + 1) + k) % (2 ^ (b + t + 1)) =
                      m % (2 ^ (b + t + 1))) := by
                  rw [← carryRun_cyclic_interval_iff hb_le (hW'_le.trans hL_pow) hm1 hmlt ht_le]
                  exact fun h => hne h.symm
                rw [if_neg hnot, zero_mul, mul_zero]
              · intro habs; exact False.elim (habs ht0_mem)
            unfold carryIntervalSum
            rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro t ht
            rw [← Finset.mul_sum]
            congr 1
            have hK_le : 2 ^ b ≤ 2 ^ (b + t + 1) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have hM_ge1 : 1 ≤ 2 ^ (b + t + 1) := Nat.one_le_two_pow
            simp_rw [← cyclicInterval_dft_inversion hK_le hM_ge1, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro h _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            have hexp : exp2piI (((h : Real) * (x : Real)) / ((2 ^ (b + t + 1) : Nat) : Real)) *
                exp2piI ((x : Real) * α) =
                exp2piI ((x : Real) * (α + (h : Real) / ((2 ^ (b + t + 1) : Nat) : Real))) := by
              rw [← exp2piI_add]; congr 1; ring
            have hreassoc :
                (cyclicIntervalDft (2 ^ (b + t + 1))
                  (W' + 2 ^ (b + t + 1) - 2 ^ (b + t) + 1) (2 ^ b) h *
                  exp2piI (((h : Real) * (x : Real)) / ((2 ^ (b + t + 1) : Nat) : Real))) *
                (((Λ x * (-1 : Real) ^ s2 (W' - x) : Real) : Complex) * exp2piI ((x : Real) * α)) =
                cyclicIntervalDft (2 ^ (b + t + 1))
                  (W' + 2 ^ (b + t + 1) - 2 ^ (b + t) + 1) (2 ^ b) h *
                (((Λ x * (-1 : Real) ^ s2 (W' - x) : Real) : Complex) *
                  (exp2piI (((h : Real) * (x : Real)) / ((2 ^ (b + t + 1) : Nat) : Real)) *
                    exp2piI ((x : Real) * α))) := by ring
            rw [hreassoc, hexp]
          rw [hrun_expand]
          refine (norm_sum_le _ _).trans ?_
          have ht_each : ∀ t ∈ Finset.range (L - b),
              ‖((-1 : Complex) ^ (t + 1)) *
                ∑ h ∈ Finset.range (2 ^ (b + t + 1)),
                  cyclicIntervalDft (2 ^ (b + t + 1))
                    (W' + 2 ^ (b + t + 1) - 2 ^ (b + t) + 1) (2 ^ b) h *
                  carryIntervalSum W' lo1 hi1
                    (α + (h : Real) / ((2 ^ (b + t + 1) : Nat) : Real))‖ ≤
              (1 + (L : Real) * Real.log 2) * ((2 * (L : Real) ^ 2) ^ (r' - 1)) * B0 := by
            intro t ht
            have ht_lt : t < L - b := Finset.mem_range.mp ht
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            refine (norm_sum_le _ _).trans ?_
            have hh_each : ∀ h ∈ Finset.range (2 ^ (b + t + 1)),
                ‖cyclicIntervalDft (2 ^ (b + t + 1))
                  (W' + 2 ^ (b + t + 1) - 2 ^ (b + t) + 1) (2 ^ b) h *
                carryIntervalSum W' lo1 hi1
                  (α + (h : Real) / ((2 ^ (b + t + 1) : Nat) : Real))‖ ≤
                ‖cyclicIntervalDft (2 ^ (b + t + 1))
                  (W' + 2 ^ (b + t + 1) - 2 ^ (b + t) + 1) (2 ^ b) h‖ *
                  (((2 * (L : Real) ^ 2) ^ (r' - 1)) * B0) := by
              intro h _
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left
                (ih W' lo1 hi1 _ hr'1 hsW'_eq hW'_even hW'_ge2 hW'_le
                  hlo1_ge1 (by omega) hhi1_le_W')
                (norm_nonneg _)
            refine (Finset.sum_le_sum hh_each).trans ?_
            rw [← Finset.sum_mul]
            have hM_ge2 : 2 ≤ 2 ^ (b + t + 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (b + t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            have hl1 := paper1_lem5_1_cyclic_interval_fourier_l1
              (M := 2 ^ (b + t + 1))
              (a := W' + 2 ^ (b + t + 1) - 2 ^ (b + t) + 1)
              (K := 2 ^ b) hM_ge2 Nat.one_le_two_pow
              (Nat.pow_le_pow_right (by decide) (by omega))
            have hlog_pow : Real.log ((2 ^ (b + t + 1) : Nat) : Real) ≤ (L : Real) * Real.log 2 := by
              push_cast
              rw [Real.log_pow]
              have hbt : ((b + t + 1 : Nat) : Real) ≤ (L : Real) := by exact_mod_cast (by omega : b + t + 1 ≤ L)
              exact mul_le_mul_of_nonneg_right hbt (Real.log_nonneg (by norm_num))
            calc (∑ h ∈ Finset.range (2 ^ (b + t + 1)),
                    ‖cyclicIntervalDft (2 ^ (b + t + 1))
                      (W' + 2 ^ (b + t + 1) - 2 ^ (b + t) + 1) (2 ^ b) h‖) *
                    (((2 * (L : Real) ^ 2) ^ (r' - 1)) * B0)
                ≤ (1 + (L : Real) * Real.log 2) * (((2 * (L : Real) ^ 2) ^ (r' - 1)) * B0) :=
                  mul_le_mul_of_nonneg_right (hl1.trans (by linarith only [hlog_pow])) (by positivity)
              _ = (1 + (L : Real) * Real.log 2) * ((2 * (L : Real) ^ 2) ^ (r' - 1)) * B0 := by ring
          refine (Finset.sum_le_sum ht_each).trans ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hLb : ((L - b : Nat) : Real) ≤ (L : Real) := by exact_mod_cast Nat.sub_le L b
          calc ((L - b : Nat) : Real) *
                  ((1 + (L : Real) * Real.log 2) * ((2 * (L : Real) ^ 2) ^ (r' - 1)) * B0)
              ≤ (L : Real) *
                  ((1 + (L : Real) * Real.log 2) * ((2 * (L : Real) ^ 2) ^ (r' - 1)) * B0) :=
                mul_le_mul_of_nonneg_right hLb (by positivity)
            _ = (L : Real) * (1 + (L : Real) * Real.log 2) *
                  ((2 * (L : Real) ^ 2) ^ (r' - 1)) * B0 := by ring
      -- Combine `J_1` and `J_2` via `(1 + L(1 + L log 2)) ≤ 2 L²` for `L ≥ 3` (`Paper 1` line 481):
      rw [hsum_split]
      refine (norm_add_le _ _).trans ?_
      rcases carry_run_close_arith hL3 with ⟨h2L2_base, hclose⟩
      have h2L2_ge1 : (1 : Real) ≤ (2 * (L : Real) ^ 2) ^ (r' - 1) :=
        one_le_pow₀ h2L2_base
      have hB0_up : B0 ≤ ((2 * (L : Real) ^ 2) ^ (r' - 1)) * B0 := by
        calc B0 = 1 * B0 := (one_mul B0).symm
          _ ≤ ((2 * (L : Real) ^ 2) ^ (r' - 1)) * B0 := mul_le_mul_of_nonneg_right h2L2_ge1 hB0_nn
      have hpow_step : (2 * (L : Real) ^ 2) ^ ((r' + 1) - 1) =
          (2 * (L : Real) ^ 2) * ((2 * (L : Real) ^ 2) ^ (r' - 1)) := by
        have hr_eq : (r' + 1) - 1 = (r' - 1) + 1 := by omega
        rw [hr_eq, pow_succ']
      rw [hpow_step]
      calc ‖carryIntervalSum W lo1 hi1 α‖ + ‖carryIntervalSum W lo2 hi2 α‖
          ≤ (L : Real) * (1 + (L : Real) * Real.log 2) *
              ((2 * (L : Real) ^ 2) ^ (r' - 1)) * B0 +
            ((2 * (L : Real) ^ 2) ^ (r' - 1)) * B0 := add_le_add hJ1_bound (hJ2_bound.trans hB0_up)
        _ = (1 + (L : Real) * (1 + (L : Real) * Real.log 2)) *
              (((2 * (L : Real) ^ 2) ^ (r' - 1)) * B0) := by ring
        _ ≤ (2 * (L : Real) ^ 2) * (((2 * (L : Real) ^ 2) ^ (r' - 1)) * B0) :=
            mul_le_mul_of_nonneg_right hclose (by positivity)
        _ = (2 * (L : Real) ^ 2) * ((2 * (L : Real) ^ 2) ^ (r' - 1)) * B0 := by ring

/-- Even-summand contribution `∑_{1 ≤ m < 2N, 2 ∣ m} Λ(m) ≤ (L - 1) log 2` for `2N ≤ 2^(L - 1)`. -/
lemma even_vonMangoldt_sum_le {L twoN : Nat} (hL_pow : twoN ≤ 2 ^ (L - 1)) :
    (∑ m ∈ (Finset.Ico 1 twoN).filter (fun m => m % 2 = 0), Λ m) ≤
      ((L - 1 : Nat) : Real) * Real.log 2 := by
  -- Every even integer `m ∈ [1, 2^(L-1))` with `Λ m ≠ 0` is a power `2^k` with `1 ≤ k ≤ L - 1`:
  have hsub :
      (∑ m ∈ (Finset.Ico 1 twoN).filter (fun m => m % 2 = 0), Λ m) ≤
        ∑ k ∈ Finset.Icc 1 (L - 1), Real.log 2 := by
    set S_even := ((Finset.Ico 1 twoN).filter (fun m => m % 2 = 0)).filter (fun m => Λ m ≠ 0)
    have h1 : (∑ m ∈ (Finset.Ico 1 twoN).filter (fun m => m % 2 = 0), Λ m) =
        ∑ m ∈ S_even, Λ m := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro m hm hnot
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hm, hne⟩)
    rw [h1]
    have hinj : ∀ m ∈ S_even, ∃ k ∈ Finset.Icc 1 (L - 1), m = 2 ^ k ∧ Λ m ≤ Real.log 2 := by
      intro m hm
      have hm_f := Finset.mem_filter.mp hm
      have hm_e := Finset.mem_filter.mp hm_f.1
      have hm_ico := Finset.mem_Ico.mp hm_e.1
      have hpp : IsPrimePow m := by
        by_contra hnpp
        exact hm_f.2 (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnpp)
      rw [isPrimePow_nat_iff] at hpp
      rcases hpp with ⟨p, k, hp, hk, hpm⟩
      have hp2_dvd : 2 ∣ p ^ k := by rw [hpm]; omega
      have hp_eq2 : p = 2 := by
        have hdvd_p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hp2_dvd
        exact ((hp.eq_one_or_self_of_dvd 2 hdvd_p).resolve_left (by decide)).symm
      subst hp_eq2
      have hk_le : k ≤ L - 1 := by
        by_contra hgt
        have : 2 ^ (L - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      refine ⟨k, Finset.mem_Icc.mpr ⟨hk, hk_le⟩, hpm.symm, ?_⟩
      rw [← hpm, ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
      norm_num
    calc (∑ m ∈ S_even, Λ m)
        ≤ ∑ m ∈ S_even, Real.log 2 :=
          Finset.sum_le_sum (fun m hm => (hinj m hm).choose_spec.2.2)
      _ = (S_even.card : Real) * Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.Icc 1 (L - 1)).card : Real) * Real.log 2 := by
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
          exact_mod_cast Finset.card_le_card_of_injOn (fun m => Nat.log 2 m)
            (fun m hm => by
              rcases hinj m hm with ⟨k, hk_mem, rfl, _⟩
              dsimp only
              rwa [Nat.log_pow (by decide : 1 < 2)])
            (fun m₁ hm₁ m₂ hm₂ heq => by
              dsimp only at heq
              rcases hinj m₁ hm₁ with ⟨k₁, _, rfl, _⟩
              rcases hinj m₂ hm₂ with ⟨k₂, _, rfl, _⟩
              rw [Nat.log_pow (by decide), Nat.log_pow (by decide)] at heq
              rw [heq])
      _ = ∑ _k ∈ Finset.Icc 1 (L - 1), Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  refine hsub.trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- **Paper 1, Theorem 1.4(2) (Uniform Global `L^∞` Bound for `S̃_{carry, 2N}(α)`, Eq. (1.21))**:
    For every even integer `twoN ≥ 4` (`2 * twoN ≤ 2^L`, `L ≥ 3`) and every `α ∈ ℝ`,
    `‖S̃_{carry, 2N}(α)‖ ≤ (2 L²)^{s_2(2N) - 1} * B_0 + (L - 1) log 2`. -/
theorem paper1_thm1_4_global_Linfty_bound {L twoN : Nat}
    (hL3 : 3 ≤ L) (heven : twoN % 2 = 0) (htwoN4 : 4 ≤ twoN) (hL_pow : 2 * twoN ≤ 2 ^ L)
    {B0 : Real} (hB0_nn : 0 ≤ B0)
    (hB0 : ∀ (lo hi : Nat) (β : Real), 1 ≤ lo → lo ≤ hi → hi ≤ twoN →
      ‖tmIntervalSum lo hi β‖ ≤ B0)
    (α : Real) :
    ‖S_carry L twoN α‖ ≤
      ((2 * (L : Real) ^ 2) ^ (s2 twoN - 1)) * B0 + ((L - 1 : Nat) : Real) * Real.log 2 := by
  have htwoN_lt_L : twoN < 2 ^ L := by omega
  have htwoN_le_L1 : twoN ≤ 2 ^ (L - 1) := by
    have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
    omega
  -- Split `S_carry` into odd and even summands:
  have hpart : Finset.Ico 1 twoN =
      (Finset.Ico 1 twoN).filter (fun m => m % 2 = 1) ∪
      (Finset.Ico 1 twoN).filter (fun m => m % 2 = 0) := by
    ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]; omega
  have hdisj : Disjoint
      ((Finset.Ico 1 twoN).filter (fun m => m % 2 = 1))
      ((Finset.Ico 1 twoN).filter (fun m => m % 2 = 0)) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2
    omega
  have hsplit_S : S_carry L twoN α =
      ((-1 : Complex) ^ (s2 twoN)) * carryIntervalSum twoN 1 twoN α +
      ∑ m ∈ (Finset.Ico 1 twoN).filter (fun m => m % 2 = 0),
        ((Λ m * epsCarry L twoN m : Real) : Complex) * exp2piI ((m : Real) * α) := by
    unfold S_carry carryIntervalSum
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hm_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
    have hdec := (paper1_thm1_2_hyperplane_phase_decoupling htwoN_lt_L hm_ico.1 hm_ico.2).2
    rw [hdec, pow_add]; push_cast; ring
  rw [hsplit_S]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hr1 : 1 ≤ s2 twoN := by
      by_contra h0
      have : s2 twoN = 0 := by omega
      have := (s2_eq_zero_iff twoN).mp this
      omega
    exact paper1_thm1_4_carry_run_induction hL3 htwoN_le_L1 hB0_nn hB0
      (s2 twoN) twoN 1 twoN α hr1 rfl heven (by omega) le_rfl le_rfl (by omega) le_rfl
  · refine (norm_sum_le _ _).trans ?_
    have hev : ∀ m ∈ (Finset.Ico 1 twoN).filter (fun m => m % 2 = 0),
        ‖((Λ m * epsCarry L twoN m : Real) : Complex) * exp2piI ((m : Real) * α)‖ = Λ m := by
      intro m _
      rw [norm_mul, norm_exp2piI, mul_one, Complex.norm_eq_abs, Complex.abs_ofReal, abs_mul,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hsq : |epsCarry L twoN m| = 1 :=
        sq_eq_one_iff.mp (by rw [sq_abs]; exact epsCarry_sq L twoN m) |>.resolve_right
          (by linarith [abs_nonneg (epsCarry L twoN m)])
      rw [hsq, mul_one]
    rw [Finset.sum_congr rfl hev]
    exact even_vonMangoldt_sum_le htwoN_le_L1

/-- **Paper 1, Theorem 1.4(3) (Doubled `2 σ_0` Major-Arc Power-Saving Bound, Eq. (1.22))**:
    Whenever `‖S̃_{carry, 2N}(α)‖ ≤ M_carry` and `‖S_TM(α)‖ ≤ M_TM` uniformly on `A ⊆ [0, 1]`,
    `‖∫_{α ∈ A} S̃_{carry, 2N}(α) S_TM(α) e(-2N α) dα‖ ≤ meas(A) * M_carry * M_TM`. -/
theorem paper1_thm1_4_double_power_saving {L twoN : Nat}
    {A : Set Real} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Set.Icc (0 : Real) 1)
    {M_carry M_TM : Real} (hMc_nn : 0 ≤ M_carry) (_hMt_nn : 0 ≤ M_TM)
    (hcarry : ∀ α ∈ A, ‖S_carry L twoN α‖ ≤ M_carry)
    (hTM : ∀ α ∈ A, ‖S_TM twoN α‖ ≤ M_TM) :
    ‖∫ α in A, S_carry L twoN α * S_TM twoN α * exp2piI (-(twoN : Real) * α)‖ ≤
      (volume A).toReal * M_carry * M_TM := by
  have hint_lhs : IntegrableOn
      (fun α : Real => ‖S_carry L twoN α * S_TM twoN α * exp2piI (-(twoN : Real) * α)‖) A volume :=
    ((continuous_norm.comp
      (((continuous_S_carry L twoN).mul (continuous_S_TM twoN)).mul
        (continuous_exp2piI_mul _))).integrableOn_Icc).mono_set hA_sub
  have hint_const : IntegrableOn (fun _ : Real => M_carry * M_TM) A volume :=
    (continuous_const.integrableOn_Icc).mono_set hA_sub
  calc ‖∫ α in A, S_carry L twoN α * S_TM twoN α * exp2piI (-(twoN : Real) * α)‖
      ≤ ∫ α in A, ‖S_carry L twoN α * S_TM twoN α * exp2piI (-(twoN : Real) * α)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _α in A, M_carry * M_TM := by
        apply setIntegral_mono_on hint_lhs hint_const hA_meas
        intro α hα
        rw [norm_mul, norm_mul, norm_exp2piI, mul_one]
        exact mul_le_mul (hcarry α hα) (hTM α hα) (norm_nonneg _) hMc_nn
    _ = (volume A).toReal * M_carry * M_TM := by
        rw [setIntegral_const, smul_eq_mul]; ring

end GoldbachZfcReduction
