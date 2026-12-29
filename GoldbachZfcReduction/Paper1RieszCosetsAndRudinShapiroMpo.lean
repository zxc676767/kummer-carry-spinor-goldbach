/-
Paper 1, Module 3: Complete Lean 4 Formalization of Paper 1 Sections 6–7 (`Theorem 1.5` and `Theorem 1.6`):
Exact Riesz-Product Dyadic-Triadic Coset Identity, Sub-Square-Root Fractal Localization,
Rudin-Shapiro Heisenberg Supremum Bound, Exact `L^4` Kurtosis `4/3`, and Bond-Dimension-4
Borrow-Memory MPO.

Formalizes in the Lean 4 v4.15.0 + Mathlib4 kernel with zero `sorry`, zero `axiom`, zero `opaque`,
and zero `native_decide`:
  1. Theorem 1.5 (`Paper 1` Section 6, `thm:riesz`, Eqs. (1.23)–(1.24) & (6.1)):
       `T_TM_riesz_product` (exact Riesz-product factorization of `T_TM(α; 2^L)` and `‖T_TM‖²`),
       `discrete_shifted_parseval` (shifted `ℤ/Mℤ` coset Parseval orthogonality),
       `paper1_thm1_5_riesz_coset_identity` (`Eq. (1.23)` exact closed-form dyadic-triadic coset sum),
       `riesz_coset_prefix_sum_eq` (exact prefix cascade sum `2 * 3^L * (4/3)^K` for all `0 ≤ K ≤ L`),
       and `paper1_thm1_5_subsqrt_dyadic_bound` (`Eq. (1.24)` `≤ 2 (√3)^L` on `0 ≤ k ≤ L/2` vs.
       exact `2 * 2^L` across `0 ≤ k ≤ L`).
  2. Theorem 1.6 (`Paper 1` Section 7, `thm:rs`, Eq. (1.25)):
       `rudin_shapiro_recursion` & `rudin_shapiro_parallelogram` (`‖P_L(α)‖² + ‖Q_L(α)‖² = 2^{L+1}`),
       `paper1_thm1_6_heisenberg_sup_bound` (`‖P_L(α)‖ ≤ √2 * (√2)^L`),
       `paper1_thm1_6_exact_L4_kurtosis` (`2^{-2L} ∫_0^1 ‖P_L(α)‖^4 dα = 4/3 - (-1)^L / (3 * 2^L)`),
       `rsBorrowMpoChain_entry_eq` & `paper1_thm1_6_bond_dim_four_borrow_mpo` (exact `4 × 4`
       borrow-memory MPO contraction representing `1_{m ≤ 2N} f_RS(2N - m)`),
       `paper1_thm1_6_rudin_shapiro_circle_duality` (`R(2N) = ∫_0^1 S̃_{RS,2N} S_RS e(-2Nα) dα`),
       and `paper1_thm1_6_rudin_shapiro_polynomial_arc_annihilation`.
-/
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.NumberTheory.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import GoldbachZfcReduction.Paper1KummerDualityAndCarryRuns

open scoped BigOperators
open ArithmeticFunction MeasureTheory

namespace GoldbachZfcReduction

/-! ### Part 1: Theorem 1.5 — Riesz-Product Dyadic-Triadic Coset Identity & Fractal Localization -/

/-- Digital Thue-Morse exponential polynomial `T_TM(α; 2^L) = ∑_{0 ≤ n < 2^L} (-1)^{s_2(n)} e(n α)`
    (`Paper 1` Section 1.2 & Theorem 1.5). -/
noncomputable def T_TM (L : Nat) (α : Real) : Complex :=
  ∑ n ∈ Finset.range (2 ^ L), ((epsTM n : Real) : Complex) * exp2piI ((n : Real) * α)

lemma s2_one : s2 1 = 1 := by
  rw [s2_split 1]; simp [s2_zero]

lemma s2_two_pow_add {L u : Nat} (hu : u < 2 ^ L) :
    s2 (2 ^ L + u) = 1 + s2 u := by
  have heq : 2 ^ L + u = 2 ^ L * 1 + u := by ring
  rw [heq, s2_mul_two_pow_add L 1 u hu, s2_one]

lemma epsTM_two_pow_add {L u : Nat} (hu : u < 2 ^ L) :
    epsTM (2 ^ L + u) = -epsTM u := by
  unfold epsTM
  rw [s2_two_pow_add hu, pow_add, pow_one]
  ring

lemma norm_one_sub_exp2piI (θ : Real) :
    ‖(1 : Complex) - exp2piI θ‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have h := norm_one_sub_exp2piI_neg (-θ)
  have hneg : -(-θ) = θ := neg_neg θ
  have harg : Real.pi * (-θ) = -(Real.pi * θ) := by ring
  rw [hneg, harg, Real.sin_neg, abs_neg] at h
  exact h

lemma norm_sq_one_sub_exp2piI (θ : Real) :
    ‖(1 : Complex) - exp2piI θ‖ ^ 2 = 4 * (Real.sin (Real.pi * θ)) ^ 2 := by
  rw [norm_one_sub_exp2piI, mul_pow, sq_abs]
  ring

/-- **Paper 1, Eq. (6.1) (Exact Riesz-Product Factorization of `T_TM(α; 2^L)`)**:
    `T_TM(α; 2^L) = ∏_{j=0}^{L-1} (1 - e(2^j α))` and
    `‖T_TM(α; 2^L)‖² = ∏_{j=0}^{L-1} 4 sin²(π · 2^j α)`. -/
theorem T_TM_riesz_product (L : Nat) (α : Real) :
    T_TM L α =
      (∏ j ∈ Finset.range L, ((1 : Complex) - exp2piI (((2 ^ j : Nat) : Real) * α))) ∧
    ‖T_TM L α‖ ^ 2 =
      (∏ j ∈ Finset.range L, (4 * (Real.sin (Real.pi * (((2 ^ j : Nat) : Real) * α))) ^ 2)) := by
  have hprod : T_TM L α =
      ∏ j ∈ Finset.range L, ((1 : Complex) - exp2piI (((2 ^ j : Nat) : Real) * α)) := by
    induction L with
    | zero =>
      unfold T_TM epsTM
      simp [s2_zero, exp2piI_zero]
    | succ L ih =>
      unfold T_TM
      have hpow : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [pow_succ']; ring
      rw [hpow, Finset.sum_range_add]
      have hsecond :
          (∑ u ∈ Finset.range (2 ^ L),
            ((epsTM (2 ^ L + u) : Real) : Complex) * exp2piI (((2 ^ L + u : Nat) : Real) * α)) =
          -(exp2piI (((2 ^ L : Nat) : Real) * α)) * T_TM L α := by
        unfold T_TM
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        have hu_lt : u < 2 ^ L := Finset.mem_range.mp hu
        rw [epsTM_two_pow_add hu_lt]
        have hexp : exp2piI (((2 ^ L + u : Nat) : Real) * α) =
            exp2piI (((2 ^ L : Nat) : Real) * α) * exp2piI ((u : Real) * α) := by
          rw [← exp2piI_add]; congr 1; push_cast; ring
        rw [hexp]
        push_cast; ring
      change T_TM L α +
          (∑ u ∈ Finset.range (2 ^ L),
            ((epsTM (2 ^ L + u) : Real) : Complex) * exp2piI (((2 ^ L + u : Nat) : Real) * α)) = _
      rw [hsecond, Finset.prod_range_succ, ← ih]
      ring
  refine ⟨hprod, ?_⟩
  rw [hprod]
  clear hprod
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, norm_mul, mul_pow, ih,
      norm_sq_one_sub_exp2piI]

/-- Periodicity mod `π` of `sin²`: `sin(x + q * π)² = sin(x)²` for all `q : Nat`. -/
lemma sin_add_nat_mul_pi_sq (x : Real) : ∀ q : Nat,
    (Real.sin (x + (q : Real) * Real.pi)) ^ 2 = (Real.sin x) ^ 2
  | 0 => by simp
  | q + 1 => by
    have harg : x + ((q + 1 : Nat) : Real) * Real.pi = (x + (q : Real) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [harg, Real.sin_add_pi, neg_sq]
    exact sin_add_nat_mul_pi_sq x q

/-- Triple-angle sine formula `sin(3 x) = 3 sin x - 4 sin³ x`. -/
lemma sin_three_mul (x : Real) :
    Real.sin (3 * x) = 3 * Real.sin x - 4 * (Real.sin x) ^ 3 := by
  have h3 : 3 * x = 2 * x + x := by ring
  rw [h3, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  have hcs := Real.sin_sq_add_cos_sq x
  have hc2 : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith
  calc 2 * Real.sin x * Real.cos x * Real.cos x + (2 * Real.cos x ^ 2 - 1) * Real.sin x
      = 2 * Real.sin x * Real.cos x ^ 2 + (2 * Real.cos x ^ 2 - 1) * Real.sin x := by ring
    _ = 2 * Real.sin x * (1 - Real.sin x ^ 2) + (2 * (1 - Real.sin x ^ 2) - 1) * Real.sin x := by
        rw [hc2]
    _ = 3 * Real.sin x - 4 * Real.sin x ^ 3 := by ring

lemma four_mul_sin_sq_pi_div_three : 4 * (Real.sin (Real.pi / 3)) ^ 2 = 3 := by
  have h3 := sin_three_mul (Real.pi / 3)
  have harg : 3 * (Real.pi / 3) = Real.pi := by ring
  rw [harg, Real.sin_pi] at h3
  have hpos : 0 < Real.sin (Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hfac : Real.sin (Real.pi / 3) * (3 - 4 * (Real.sin (Real.pi / 3)) ^ 2) = 0 := by
    linarith
  rcases mul_eq_zero.mp hfac with h0 | h0
  · linarith
  · linarith

lemma four_mul_sin_sq_pi_div_six : 4 * (Real.sin (Real.pi / 6)) ^ 2 = 1 := by
  have h3 := sin_three_mul (Real.pi / 6)
  have harg : 3 * (Real.pi / 6) = Real.pi / 2 := by ring
  rw [harg, Real.sin_pi_div_two] at h3
  have hpos : 0 < Real.sin (Real.pi / 6) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hfac : (Real.sin (Real.pi / 6) + 1) * (2 * Real.sin (Real.pi / 6) - 1) ^ 2 = 0 := by
    linarith
  rcases mul_eq_zero.mp hfac with h0 | h0
  · linarith
  · have hlin : 2 * Real.sin (Real.pi / 6) - 1 = 0 := sq_eq_zero_iff.mp h0
    nlinarith

/-- For every `m : Nat` with `¬ (3 ∣ m)`, `4 sin²(π m / 3) = 3`. -/
lemma four_mul_sin_sq_nat_div_three {m : Nat} (hm : ¬ (3 ∣ m)) :
    4 * (Real.sin (Real.pi * ((m : Real) / 3))) ^ 2 = 3 := by
  set q := m / 3
  set r := m % 3
  have hm_eq : m = r + 3 * q := (Nat.mod_add_div m 3).symm
  have hr_cases : r = 1 ∨ r = 2 := by dsimp [r]; omega
  have harg : Real.pi * ((m : Real) / 3) = Real.pi * ((r : Real) / 3) + (q : Real) * Real.pi := by
    conv_lhs => rw [hm_eq]
    push_cast; ring
  rw [harg, sin_add_nat_mul_pi_sq]
  rcases hr_cases with hr1 | hr2
  · rw [hr1]; push_cast
    rw [show Real.pi * (1 / 3) = Real.pi / 3 by ring]
    exact four_mul_sin_sq_pi_div_three
  · rw [hr2]; push_cast
    rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
    exact four_mul_sin_sq_pi_div_three

/-- For every `a : Nat` with `a % 6 = 1 ∨ a % 6 = 5`, `4 sin²(π a / 6) = 1`. -/
lemma four_mul_sin_sq_nat_div_six {a : Nat} (ha : a % 6 = 1 ∨ a % 6 = 5) :
    4 * (Real.sin (Real.pi * ((a : Real) / 6))) ^ 2 = 1 := by
  set q := a / 6
  set r := a % 6
  have ha_eq : a = r + 6 * q := (Nat.mod_add_div a 6).symm
  have harg : Real.pi * ((a : Real) / 6) =
      Real.pi * ((r : Real) / 6) + (q : Real) * Real.pi := by
    conv_lhs => rw [ha_eq]
    push_cast; ring
  rw [harg, sin_add_nat_mul_pi_sq]
  rcases ha with hr1 | hr5
  · change r = 1 at hr1; rw [hr1]; push_cast
    rw [show Real.pi * (1 / 6) = Real.pi / 6 by ring]
    exact four_mul_sin_sq_pi_div_six
  · change r = 5 at hr5; rw [hr5]; push_cast
    rw [show Real.pi * (5 / 6) = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub]
    exact four_mul_sin_sq_pi_div_six

/-- Shifted discrete Parseval identity on `ℤ/Mℤ` (`Paper 1` Section 6 line 509):
    For any `M ≥ 1`, real shift `θ₀ ∈ ℝ`, and `c : Nat → Complex`,
    `∑_{b=0}^{M-1} ‖∑_{m=0}^{M-1} c_m e(m (θ₀ + b / M))‖² = M ∑_{m=0}^{M-1} ‖c_m‖²`. -/
theorem discrete_shifted_parseval {M : Nat} (hM : 1 ≤ M) (θ₀ : Real) (c : Nat → Complex) :
    (∑ b ∈ Finset.range M,
      ‖∑ m ∈ Finset.range M,
        c m * exp2piI ((m : Real) * (θ₀ + (b : Real) / (M : Real)))‖ ^ 2) =
      (M : Real) * (∑ m ∈ Finset.range M, ‖c m‖ ^ 2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hnorm_sq : ∀ z : Complex, ((‖z‖ ^ 2 : Real) : Complex) = z * starRingEnd Complex z :=
    ofReal_norm_sq_eq_mul_conj
  simp_rw [hnorm_sq]
  have hexpand : ∀ b : Nat,
      (∑ m ∈ Finset.range M, c m * exp2piI ((m : Real) * (θ₀ + (b : Real) / (M : Real)))) *
      starRingEnd Complex
        (∑ n ∈ Finset.range M, c n * exp2piI ((n : Real) * (θ₀ + (b : Real) / (M : Real)))) =
      ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
        (c m * starRingEnd Complex (c n) * exp2piI (((m : Real) - (n : Real)) * θ₀)) *
          exp2piI (((b : Real) * (((m : Int) - (n : Int) : Int) : Real)) / (M : Real)) := by
    intro b
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [map_mul, star_exp2piI]
    have hexp : exp2piI ((m : Real) * (θ₀ + (b : Real) / (M : Real))) *
        exp2piI (-((n : Real) * (θ₀ + (b : Real) / (M : Real)))) =
        exp2piI (((m : Real) - (n : Real)) * θ₀) *
          exp2piI (((b : Real) * (((m : Int) - (n : Int) : Int) : Real)) / (M : Real)) := by
      rw [← exp2piI_add, ← exp2piI_add]
      congr 1; push_cast; ring
    calc (c m * exp2piI ((m : Real) * (θ₀ + (b : Real) / (M : Real)))) *
            ((starRingEnd Complex) (c n) * exp2piI (-((n : Real) * (θ₀ + (b : Real) / (M : Real)))))
        = (c m * (starRingEnd Complex) (c n)) *
            (exp2piI ((m : Real) * (θ₀ + (b : Real) / (M : Real))) *
              exp2piI (-((n : Real) * (θ₀ + (b : Real) / (M : Real))))) := by ring
      _ = (c m * (starRingEnd Complex) (c n) * exp2piI (((m : Real) - (n : Real)) * θ₀)) *
            exp2piI (((b : Real) * (((m : Int) - (n : Int) : Int) : Real)) / (M : Real)) := by
          rw [hexp]; ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  calc (∑ m ∈ Finset.range M,
          ∑ b ∈ Finset.range M,
            ∑ n ∈ Finset.range M,
              (c m * (starRingEnd Complex) (c n) * exp2piI (((m : Real) - (n : Real)) * θ₀)) *
                exp2piI (((b : Real) * (((m : Int) - (n : Int) : Int) : Real)) / (M : Real)))
      = ∑ m ∈ Finset.range M,
          ∑ n ∈ Finset.range M,
            (c m * (starRingEnd Complex) (c n) * exp2piI (((m : Real) - (n : Real)) * θ₀)) *
              ∑ b ∈ Finset.range M,
                exp2piI (((b : Real) * (((m : Int) - (n : Int) : Int) : Real)) / (M : Real)) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro n _
        rw [← Finset.mul_sum]
    _ = (M : Complex) * ∑ m ∈ Finset.range M, c m * (starRingEnd Complex) (c m) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hm_lt : m < M := Finset.mem_range.mp hm
        rw [Finset.sum_eq_single m]
        · rw [sum_roots_of_unity_mod hM]
          simp only [sub_self, dvd_zero, ↓reduceIte, zero_mul, exp2piI_zero, mul_one]
          ring
        · intro n hn hne
          have hn_lt : n < M := Finset.mem_range.mp hn
          rw [sum_roots_of_unity_mod hM]
          have hnot_dvd : ¬ ((M : Int) ∣ ((m : Int) - (n : Int))) := by
            rintro ⟨q, hq⟩
            have hq0 : q = 0 := by
              by_contra hq_ne
              have habs : (M : Int) ≤ |(M : Int) * q| := by
                rw [abs_mul, abs_of_nonneg (by omega)]
                have hq1 : (1 : Int) ≤ |q| := Int.one_le_abs hq_ne
                nlinarith
              rw [← hq] at habs
              rcases le_total (m : Int) (n : Int) with hle | hle
              · rw [abs_of_nonpos (by linarith)] at habs; omega
              · rw [abs_of_nonneg (by linarith)] at habs; omega
            rw [hq0, mul_zero] at hq
            exact hne (by omega)
          rw [if_neg hnot_dvd, mul_zero]
        · intro habs; exact False.elim (habs hm)

lemma shifted_coset_sum_T_TM (d : Nat) (θ₀ : Real) :
    (∑ b ∈ Finset.range (2 ^ d),
      ‖T_TM d (θ₀ + (b : Real) / ((2 ^ d : Nat) : Real))‖ ^ 2) = (4 : Real) ^ d := by
  unfold T_TM
  rw [discrete_shifted_parseval (Nat.one_le_two_pow) θ₀ (fun m => ((epsTM m : Real) : Complex))]
  have hunit : ∀ m ∈ Finset.range (2 ^ d), ‖((epsTM m : Real) : Complex)‖ ^ 2 = 1 := by
    intro m _
    rw [Complex.norm_eq_abs, Complex.abs_ofReal, sq_abs]
    exact epsTM_sq m
  rw [Finset.sum_congr rfl hunit, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  calc (2 : Real) ^ d * (2 : Real) ^ d = ((2 : Real) * 2) ^ d := (mul_pow 2 2 d).symm
    _ = (4 : Real) ^ d := by norm_num

lemma not_three_dvd_two_pow_mul {r a : Nat} (ha : ¬ (3 ∣ a)) : ¬ (3 ∣ 2 ^ r * a) := by
  intro hdvd
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hdvd with h2 | h3
  · have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2
    omega
  · exact ha h3

lemma coprime_three_mul_two_pow_iff {k a : Nat} (hk : 1 ≤ k) :
    Nat.Coprime a (3 * 2 ^ k) ↔ (a % 6 = 1 ∨ a % 6 = 5) := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (by omega : 0 < k)]
  have hc3 : Nat.Coprime a 3 ↔ ¬ (3 ∣ a) := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  have hc2 : Nat.Coprime a 2 ↔ ¬ (2 ∣ a) := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  rw [hc3, hc2]
  omega

/-- **Paper 1, Theorem 1.5(1) (Exact Closed-Form Riesz-Product Dyadic-Triadic Coset Identity, Eq. (1.23))**:
    For every integer `L ≥ 0` and every `0 ≤ k ≤ L`,
    `∑_{0 ≤ a < 3 · 2^k, gcd(a, 3 · 2^k) = 1} ‖T_TM(a / (3 · 2^k); 2^L)‖²`
    equals `2 · 3^L` when `k = 0`, and `(1 / 2) · 3^L · (4 / 3)^k` when `1 ≤ k ≤ L`. -/
theorem paper1_thm1_5_riesz_coset_identity {L k : Nat} (hkL : k ≤ L) :
    (∑ a ∈ (Finset.range (3 * 2 ^ k)).filter (fun a => Nat.Coprime a (3 * 2 ^ k)),
      ‖T_TM L ((a : Real) / ((3 * 2 ^ k : Nat) : Real))‖ ^ 2) =
    if k = 0 then 2 * (3 : Real) ^ L
    else (1 / 2 : Real) * (3 : Real) ^ L * ((4 : Real) / 3) ^ k := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [if_pos rfl]
    have hset : (Finset.range (3 * 2 ^ 0)).filter (fun a => Nat.Coprime a (3 * 2 ^ 0)) =
        ({1, 2} : Finset Nat) := by decide
    rw [hset, Finset.sum_pair (by decide)]
    have heval : ∀ a : Nat, ¬ (3 ∣ a) →
        ‖T_TM L ((a : Real) / ((3 * 2 ^ 0 : Nat) : Real))‖ ^ 2 = (3 : Real) ^ L := by
      intro a ha
      rw [(T_TM_riesz_product L _).2]
      have hterm : ∀ j ∈ Finset.range L,
          4 * (Real.sin (Real.pi * (((2 ^ j : Nat) : Real) *
            ((a : Real) / ((3 * 2 ^ 0 : Nat) : Real))))) ^ 2 = 3 := by
        intro j _
        have harg : ((2 ^ j : Nat) : Real) * ((a : Real) / ((3 * 2 ^ 0 : Nat) : Real)) =
            ((2 ^ j * a : Nat) : Real) / 3 := by push_cast; ring
        rw [harg]
        exact four_mul_sin_sq_nat_div_three (not_three_dvd_two_pow_mul ha)
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
    rw [heval 1 (by omega), heval 2 (by omega)]
    ring
  · rw [if_neg hk0]
    have hk1 : 1 ≤ k := by omega
    set d := k - 1
    have hk_eq : k = d + 1 := by omega
    set M := 2 ^ d
    have h32k : 3 * 2 ^ k = 6 * M := by dsimp [M]; rw [hk_eq, pow_succ']; ring
    -- Pointwise factorization of `‖T_TM L (a / (3 * 2^k))‖²` for `a % 6 ∈ {1, 5}`:
    have hfactor : ∀ a : Nat, (a % 6 = 1 ∨ a % 6 = 5) →
        ‖T_TM L ((a : Real) / ((3 * 2 ^ k : Nat) : Real))‖ ^ 2 =
          (3 : Real) ^ (L - k) * ‖T_TM d ((a : Real) / ((3 * 2 ^ k : Nat) : Real))‖ ^ 2 := by
      intro a ha6
      set α : Real := (a : Real) / ((3 * 2 ^ k : Nat) : Real)
      rw [(T_TM_riesz_product L α).2, (T_TM_riesz_product d α).2]
      have hL_split : L = (d + 1) + (L - k) := by omega
      conv_lhs => rw [hL_split]
      rw [Finset.prod_range_add, Finset.prod_range_succ]
      have hmid : 4 * (Real.sin (Real.pi * (((2 ^ d : Nat) : Real) * α))) ^ 2 = 1 := by
        have harg : ((2 ^ d : Nat) : Real) * α = (a : Real) / 6 := by
          dsimp [α]
          have hM_ne : ((2 ^ d : Nat) : Real) ≠ 0 := by positivity
          rw [h32k]; dsimp [M]; push_cast; field_simp [hM_ne]; ring
        rw [harg]
        exact four_mul_sin_sq_nat_div_six ha6
      have hhigh : (∏ r ∈ Finset.range (L - k),
          4 * (Real.sin (Real.pi * (((2 ^ ((d + 1) + r) : Nat) : Real) * α))) ^ 2) =
          (3 : Real) ^ (L - k) := by
        have ha3 : ¬ (3 ∣ a) := by omega
        have hterm : ∀ r ∈ Finset.range (L - k),
            4 * (Real.sin (Real.pi * (((2 ^ ((d + 1) + r) : Nat) : Real) * α))) ^ 2 = 3 := by
          intro r _
          have harg : ((2 ^ ((d + 1) + r) : Nat) : Real) * α =
              ((2 ^ r * a : Nat) : Real) / 3 := by
            dsimp [α]
            have hpow_ne : ((2 ^ k : Nat) : Real) ≠ 0 := by positivity
            rw [← hk_eq, pow_add]
            push_cast; field_simp [hpow_ne]; ring
          rw [harg]
          exact four_mul_sin_sq_nat_div_three (not_three_dvd_two_pow_mul ha3)
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
      rw [hmid, mul_one, hhigh, mul_comm]
    -- Partition the coprime numerators `< 6 * M` into `{1 + 6 * b : b < M}` and `{5 + 6 * b : b < M}`:
    let S1 : Finset Nat := (Finset.range M).image (fun b => 1 + 6 * b)
    let S5 : Finset Nat := (Finset.range M).image (fun b => 5 + 6 * b)
    have hpart : (Finset.range (3 * 2 ^ k)).filter (fun a => Nat.Coprime a (3 * 2 ^ k)) =
        S1 ∪ S5 := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, coprime_three_mul_two_pow_iff hk1,
        Finset.mem_union, S1, S5, Finset.mem_image]
      rw [h32k]
      constructor
      · rintro ⟨hlt, h1 | h5⟩
        · left; refine ⟨a / 6, ?_, by omega⟩; omega
        · right; refine ⟨a / 6, ?_, by omega⟩; omega
      · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact ⟨by omega, Or.inl (by omega)⟩
        · exact ⟨by omega, Or.inr (by omega)⟩
    have hdisj : Disjoint S1 S5 := by
      rw [Finset.disjoint_left]
      intro a ha1 ha5
      simp only [S1, S5, Finset.mem_image] at ha1 ha5
      rcases ha1 with ⟨b1, _, rfl⟩
      rcases ha5 with ⟨b5, _, heq⟩
      omega
    rw [hpart, Finset.sum_union hdisj]
    have hinj1 : Set.InjOn (fun b : Nat => 1 + 6 * b) (Finset.range M : Set Nat) := by
      intro b1 _ b2 _ h; dsimp only at h; omega
    have hinj5 : Set.InjOn (fun b : Nat => 5 + 6 * b) (Finset.range M : Set Nat) := by
      intro b1 _ b2 _ h; dsimp only at h; omega
    rw [Finset.sum_image hinj1, Finset.sum_image hinj5]
    have hM_def : M = 2 ^ d := rfl
    have hM_ne : (M : Real) ≠ 0 := by dsimp [M]; positivity
    have hsum1 : (∑ b ∈ Finset.range M,
        ‖T_TM L (((1 + 6 * b : Nat) : Real) / ((3 * 2 ^ k : Nat) : Real))‖ ^ 2) =
        (3 : Real) ^ (L - k) * (4 : Real) ^ d := by
      have ht1 : ∀ b ∈ Finset.range M,
          ‖T_TM L (((1 + 6 * b : Nat) : Real) / ((3 * 2 ^ k : Nat) : Real))‖ ^ 2 =
            (3 : Real) ^ (L - k) *
              ‖T_TM d ((1 : Real) / ((3 * 2 ^ k : Nat) : Real) +
                (b : Real) / ((2 ^ d : Nat) : Real))‖ ^ 2 := by
        intro b _
        rw [hfactor (1 + 6 * b) (Or.inl (by omega))]
        apply congrArg (fun x : Real => (3 : Real) ^ (L - k) * ‖T_TM d x‖ ^ 2)
        rw [← hM_def, h32k]; push_cast; field_simp [hM_ne]; ring
      rw [Finset.sum_congr rfl ht1, ← Finset.mul_sum, hM_def,
        shifted_coset_sum_T_TM d ((1 : Real) / ((3 * 2 ^ k : Nat) : Real))]
    have hsum5 : (∑ b ∈ Finset.range M,
        ‖T_TM L (((5 + 6 * b : Nat) : Real) / ((3 * 2 ^ k : Nat) : Real))‖ ^ 2) =
        (3 : Real) ^ (L - k) * (4 : Real) ^ d := by
      have ht5 : ∀ b ∈ Finset.range M,
          ‖T_TM L (((5 + 6 * b : Nat) : Real) / ((3 * 2 ^ k : Nat) : Real))‖ ^ 2 =
            (3 : Real) ^ (L - k) *
              ‖T_TM d ((5 : Real) / ((3 * 2 ^ k : Nat) : Real) +
                (b : Real) / ((2 ^ d : Nat) : Real))‖ ^ 2 := by
        intro b _
        rw [hfactor (5 + 6 * b) (Or.inr (by omega))]
        apply congrArg (fun x : Real => (3 : Real) ^ (L - k) * ‖T_TM d x‖ ^ 2)
        rw [← hM_def, h32k]; push_cast; field_simp [hM_ne]; ring
      rw [Finset.sum_congr rfl ht5, ← Finset.mul_sum, hM_def,
        shifted_coset_sum_T_TM d ((5 : Real) / ((3 * 2 ^ k : Nat) : Real))]
    rw [hsum1, hsum5]
    have h3_split : (3 : Real) ^ L = (3 : Real) ^ (L - k) * (3 : Real) ^ k := by
      rw [← pow_add]; congr 1; omega
    have h4_split : (4 : Real) ^ k = 4 * (4 : Real) ^ d := by
      rw [hk_eq, pow_succ']
    have h3k_ne : (3 : Real) ^ k ≠ 0 := by positivity
    rw [div_pow, h3_split, h4_split]
    field_simp [h3k_ne]
    ring

/-- Exact closed-form dyadic-triadic cascade prefix sum for any `0 ≤ K ≤ L`:
    `∑_{k=0}^K ∑_{gcd(a, 3·2^k) = 1} ‖T_TM(a / (3·2^k); 2^L)‖² = 2 · 3^L · (4 / 3)^K`. -/
theorem riesz_coset_prefix_sum_eq {L K : Nat} (hKL : K ≤ L) :
    (∑ k ∈ Finset.range (K + 1),
      ∑ a ∈ (Finset.range (3 * 2 ^ k)).filter (fun a => Nat.Coprime a (3 * 2 ^ k)),
        ‖T_TM L ((a : Real) / ((3 * 2 ^ k : Nat) : Real))‖ ^ 2) =
      2 * (3 : Real) ^ L * ((4 : Real) / 3) ^ K := by
  induction K with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton,
      paper1_thm1_5_riesz_coset_identity (Nat.zero_le L)]
    simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih (by omega),
      paper1_thm1_5_riesz_coset_identity hKL, if_neg (Nat.succ_ne_zero K), pow_succ']
    ring

/-- **Paper 1, Theorem 1.5(2) (Sub-Square-Root Dyadic Negligibility vs. Cantor Bulk, Eq. (1.24))**:
    1. Summing `2^{-L} ‖T_TM(a / (3 · 2^k); 2^L)‖²` over `0 ≤ k ≤ ⌊L / 2⌋` satisfies
       `≤ 2 (√3)^L` (`= o(2^L)`);
    2. Extending the cascade across `0 ≤ k ≤ L` recovers identically `2 · 2^L = Θ(2^L)`. -/
theorem paper1_thm1_5_subsqrt_dyadic_bound (L : Nat) :
    ((1 : Real) / ((2 ^ L : Nat) : Real)) *
      (∑ k ∈ Finset.range (L / 2 + 1),
        ∑ a ∈ (Finset.range (3 * 2 ^ k)).filter (fun a => Nat.Coprime a (3 * 2 ^ k)),
          ‖T_TM L ((a : Real) / ((3 * 2 ^ k : Nat) : Real))‖ ^ 2) ≤
      2 * (Real.sqrt 3) ^ L ∧
    ((1 : Real) / ((2 ^ L : Nat) : Real)) *
      (∑ k ∈ Finset.range (L + 1),
        ∑ a ∈ (Finset.range (3 * 2 ^ k)).filter (fun a => Nat.Coprime a (3 * 2 ^ k)),
          ‖T_TM L ((a : Real) / ((3 * 2 ^ k : Nat) : Real))‖ ^ 2) =
      2 * (2 : Real) ^ L := by
  have h2L_ne : (2 : Real) ^ L ≠ 0 := by positivity
  have h3L_ne : (3 : Real) ^ L ≠ 0 := by positivity
  constructor
  · rw [riesz_coset_prefix_sum_eq (Nat.div_le_self L 2)]
    push_cast
    set q := L / 2
    set r := L % 2
    have hL_eq : L = 2 * q + r := by dsimp [q, r]; omega
    have hr_cases : r = 0 ∨ r = 1 := by dsimp [r]; omega
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpow_2q : (Real.sqrt 3) ^ (2 * q) = (3 : Real) ^ q := by
      rw [pow_mul, hsq3]
    rcases hr_cases with hr0 | hr1
    · have hL2q : L = 2 * q := by omega
      have h3q_ne : (3 : Real) ^ q ≠ 0 := by positivity
      have h2_2q : (2 : Real) ^ (2 * q) = (4 : Real) ^ q := by
        rw [pow_mul]; norm_num
      have h4q_ne : (4 : Real) ^ q ≠ 0 := by positivity
      have heq : (1 / (2 : Real) ^ L) * (2 * (3 : Real) ^ L * ((4 : Real) / 3) ^ q) =
          2 * (Real.sqrt 3) ^ L := by
        rw [hL2q, hpow_2q, h2_2q, div_pow, pow_mul (3 : Real) 2 q]
        have h9 : (3 : Real) ^ 2 = 3 * 3 := by ring
        rw [h9, mul_pow]
        field_simp [h4q_ne, h3q_ne]
        ring
      linarith
    · have hL2q1 : L = 2 * q + 1 := by omega
      have h3q_ne : (3 : Real) ^ q ≠ 0 := by positivity
      have h2_2q1 : (2 : Real) ^ (2 * q + 1) = 2 * (4 : Real) ^ q := by
        rw [pow_add, pow_one, pow_mul]; norm_num; ring
      have h4q_ne : (4 : Real) ^ q ≠ 0 := by positivity
      have hlhs : (1 / (2 : Real) ^ L) * (2 * (3 : Real) ^ L * ((4 : Real) / 3) ^ q) =
          (3 : Real) * (3 : Real) ^ q := by
        rw [hL2q1, h2_2q1, div_pow, pow_add (3 : Real) (2 * q) 1, pow_one, pow_mul (3 : Real) 2 q]
        have h9 : (3 : Real) ^ 2 = 3 * 3 := by ring
        rw [h9, mul_pow]
        field_simp [h4q_ne, h3q_ne]
        ring
      have hrhs : 2 * (Real.sqrt 3) ^ L = (2 * Real.sqrt 3) * (3 : Real) ^ q := by
        rw [hL2q1, pow_add, pow_one, hpow_2q]; ring
      rw [hlhs, hrhs]
      have h3_lt : (3 : Real) ≤ 2 * Real.sqrt 3 := by
        have hpos : 0 < 2 * Real.sqrt 3 + 3 := by positivity
        have hprod : (2 * Real.sqrt 3 - 3) * (2 * Real.sqrt 3 + 3) = 3 := by
          calc (2 * Real.sqrt 3 - 3) * (2 * Real.sqrt 3 + 3)
              = 4 * (Real.sqrt 3) ^ 2 - 9 := by ring
            _ = 3 := by rw [hsq3]; norm_num
        nlinarith
      exact mul_le_mul_of_nonneg_right h3_lt (by positivity)
  · rw [riesz_coset_prefix_sum_eq (le_rfl : L ≤ L)]
    push_cast
    rw [div_pow]
    have h4L : (4 : Real) ^ L = (2 : Real) ^ L * (2 : Real) ^ L := by
      rw [← mul_pow]; norm_num
    rw [h4L]
    field_simp [h2L_ne, h3L_ne]
    ring

/-! ### Part 2: Theorem 1.6 — Rudin-Shapiro Heisenberg Bound, Exact `L^4` Kurtosis `4/3`, & Borrow MPO -/

/-- Count `s_{11}(n) = ∑_{j ≥ 0} b_j(n) b_{j+1}(n)` of adjacent `11`-blocks in binary `n`. -/
def s11 (n : Nat) : Nat :=
  if n = 0 then 0 else ((n % 2) * ((n / 2) % 2)) + s11 (n / 2)
termination_by n
decreasing_by omega

lemma s11_zero : s11 0 = 0 := by
  unfold s11; rfl

lemma s11_split (n : Nat) : s11 n = (n % 2) * ((n / 2) % 2) + s11 (n / 2) := by
  by_cases hn : n = 0
  · subst hn; simp [s11_zero]
  · conv_lhs => unfold s11
    rw [if_neg hn]

/-- Rudin-Shapiro `11`-block spinor `f_RS(n) = (-1)^{s_{11}(n)}` (`Paper 1` Theorem 1.6). -/
def f_RS (n : Nat) : Real := (-1 : Real) ^ (s11 n)

lemma f_RS_sq (n : Nat) : (f_RS n) ^ 2 = 1 := by
  unfold f_RS
  rw [← pow_mul, mul_comm _ 2, pow_mul]
  norm_num

/-- Rudin-Shapiro polynomial `P_L(α) = ∑_{0 ≤ n < 2^L} f_RS(n) e(n α)`. -/
noncomputable def P_RS (L : Nat) (α : Real) : Complex :=
  ∑ n ∈ Finset.range (2 ^ L), ((f_RS n : Real) : Complex) * exp2piI ((n : Real) * α)

/-- Companion Rudin-Shapiro polynomial `Q_L(α) = ∑_{0 ≤ u < 2^L} (-1)^{s_{11}(u) + b_{L-1}(u)} e(u α)`. -/
noncomputable def Q_RS (L : Nat) (α : Real) : Complex :=
  ∑ u ∈ Finset.range (2 ^ L),
    (((-1 : Real) ^ (s11 u + bitAt (L - 1) u) : Real) : Complex) * exp2piI ((u : Real) * α)

lemma s11_two_pow_add : ∀ {L u : Nat}, 1 ≤ L → u < 2 ^ L →
    s11 (2 ^ L + u) = s11 u + bitAt (L - 1) u
  | 0, _, hL, _ => by omega
  | 1, u, _, hu => by
    have hu2 : u < 2 := by simpa using hu
    interval_cases u
    · change s11 2 = s11 0 + bitAt 0 0
      rw [s11_split 2, s11_split 1, s11_zero]; simp [bitAt]
    · change s11 3 = s11 1 + bitAt 0 1
      rw [s11_split 3, s11_split 1, s11_zero]; simp [bitAt]
  | L + 2, u, _, hu => by
    have hpow2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := pow_succ' 2 (L + 1)
    have hpow1 : 2 ^ (L + 1) = 2 * 2 ^ L := pow_succ' 2 L
    have hdiv_lt : u / 2 < 2 ^ (L + 1) := by rw [hpow2] at hu; omega
    have hmod0 : (2 ^ (L + 2) + u) % 2 = u % 2 := by rw [hpow2]; omega
    have hdiv0 : (2 ^ (L + 2) + u) / 2 = 2 ^ (L + 1) + (u / 2) := by rw [hpow2]; omega
    have hmod1 : (2 ^ (L + 1) + (u / 2)) % 2 = (u / 2) % 2 := by rw [hpow1]; omega
    rw [s11_split (2 ^ (L + 2) + u), hmod0, hdiv0, hmod1,
      s11_two_pow_add (by omega : 1 ≤ L + 1) hdiv_lt, s11_split u]
    have hbit : bitAt ((L + 2) - 1) u = bitAt ((L + 1) - 1) (u / 2) := by
      simpa using bitAt_succ L u
    rw [hbit]; omega

/-- Rudin-Shapiro recursion `P_{L+1}(α) = P_L(α) + e(2^L α) Q_L(α)` and
    `Q_{L+1}(α) = P_L(α) - e(2^L α) Q_L(α)` for all `L ≥ 1` (`Paper 1` line 527). -/
theorem rudin_shapiro_recursion {L : Nat} (hL : 1 ≤ L) (α : Real) :
    P_RS (L + 1) α = P_RS L α + exp2piI (((2 ^ L : Nat) : Real) * α) * Q_RS L α ∧
    Q_RS (L + 1) α = P_RS L α - exp2piI (((2 ^ L : Nat) : Real) * α) * Q_RS L α := by
  have hpow : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [pow_succ']; ring
  constructor
  · unfold P_RS
    rw [hpow, Finset.sum_range_add]
    congr 1
    unfold Q_RS f_RS
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    have hu_lt : u < 2 ^ L := Finset.mem_range.mp hu
    rw [s11_two_pow_add hL hu_lt]
    have hexp : exp2piI (((2 ^ L + u : Nat) : Real) * α) =
        exp2piI (((2 ^ L : Nat) : Real) * α) * exp2piI ((u : Real) * α) := by
      rw [← exp2piI_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  · conv_lhs => unfold Q_RS
    simp only [Nat.add_sub_cancel]
    rw [hpow, Finset.sum_range_add]
    have hfirst :
        (∑ u ∈ Finset.range (2 ^ L),
          (((-1 : Real) ^ (s11 u + bitAt L u) : Real) : Complex) * exp2piI ((u : Real) * α)) =
        P_RS L α := by
      unfold P_RS f_RS
      apply Finset.sum_congr rfl
      intro u hu
      have hu_lt : u < 2 ^ L := Finset.mem_range.mp hu
      have hb0 : bitAt L u = 0 := by
        unfold bitAt; rw [Nat.div_eq_of_lt hu_lt]
      rw [hb0, add_zero]
    have hsecond :
        (∑ u ∈ Finset.range (2 ^ L),
          (((-1 : Real) ^ (s11 (2 ^ L + u) + bitAt L (2 ^ L + u)) : Real) : Complex) *
            exp2piI (((2 ^ L + u : Nat) : Real) * α)) =
        -(exp2piI (((2 ^ L : Nat) : Real) * α) * Q_RS L α) := by
      unfold Q_RS
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      have hu_lt : u < 2 ^ L := Finset.mem_range.mp hu
      have hb1 : bitAt L (2 ^ L + u) = 1 := by
        unfold bitAt
        have hpos : 0 < 2 ^ L := Nat.two_pow_pos L
        have hdiv : (2 ^ L + u) / (2 ^ L) = 1 := by
          rw [add_comm, show u + 2 ^ L = u + 2 ^ L * 1 by ring,
            Nat.add_mul_div_left u 1 hpos, Nat.div_eq_of_lt hu_lt]
        rw [hdiv]
      rw [s11_two_pow_add hL hu_lt, hb1, pow_add (-1 : Real) _ 1, pow_one]
      have hexp : exp2piI (((2 ^ L + u : Nat) : Real) * α) =
          exp2piI (((2 ^ L : Nat) : Real) * α) * exp2piI ((u : Real) * α) := by
        rw [← exp2piI_add]; congr 1; push_cast; ring
      rw [hexp]; push_cast; ring
    rw [hfirst, hsecond, sub_eq_add_neg]

lemma complex_parallelogram_norm_sq (z w : Complex) :
    ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hn : ∀ u : Complex, ((‖u‖ ^ 2 : Real) : Complex) = u * starRingEnd Complex u :=
    ofReal_norm_sq_eq_mul_conj
  rw [hn (z + w), hn (z - w), hn z, hn w, map_add, map_sub]
  ring

lemma P_RS_one_eq (α : Real) : P_RS 1 α = 1 + exp2piI α := by
  unfold P_RS f_RS
  rw [show (2 ^ 1 : Nat) = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one]
  have hs0 : s11 0 = 0 := s11_zero
  have hs1 : s11 1 = 0 := by rw [s11_split 1, s11_zero]
  rw [hs0, hs1]
  simp [exp2piI_zero]

lemma Q_RS_one_eq (α : Real) : Q_RS 1 α = 1 - exp2piI α := by
  unfold Q_RS
  rw [show (2 ^ 1 : Nat) = 2 by decide, show (1 - 1 : Nat) = 0 by decide,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hs0 : s11 0 = 0 := s11_zero
  have hs1 : s11 1 = 0 := by rw [s11_split 1, s11_zero]
  rw [hs0, hs1]
  simp only [bitAt, pow_zero, Nat.div_one, Nat.zero_mod, add_zero, pow_one,
    Nat.cast_zero, zero_mul, exp2piI_zero, mul_one, Nat.cast_one, one_mul]
  norm_num
  ring

/-- Exact Rudin-Shapiro parallelogram conservation law `‖P_L(α)‖² + ‖Q_L(α)‖² = 2^{L+1}`
    for all `L ≥ 1` and all `α ∈ ℝ`. -/
theorem rudin_shapiro_parallelogram {L : Nat} (hL : 1 ≤ L) (α : Real) :
    ‖P_RS L α‖ ^ 2 + ‖Q_RS L α‖ ^ 2 = (2 : Real) ^ (L + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, L = d + 1 := ⟨L - 1, by omega⟩
  induction d with
  | zero =>
    rw [P_RS_one_eq, Q_RS_one_eq, complex_parallelogram_norm_sq, norm_one, norm_exp2piI]
    norm_num
  | succ d ih =>
    rcases rudin_shapiro_recursion (by omega : 1 ≤ d + 1) α with ⟨hP, hQ⟩
    rw [hP, hQ, complex_parallelogram_norm_sq, norm_mul, norm_exp2piI, one_mul,
      ih (by omega), pow_succ' (2 : Real) (d + 1 + 1)]

/-- **Paper 1, Theorem 1.6(1a) (Heisenberg Supremum Bound, Eq. (1.25a))**:
    Uniformly for all `L ≥ 1` and all `α ∈ ℝ`,
    `‖P_L(α)‖² ≤ 2^{L+1}` and `‖P_L(α)‖ ≤ √2 · (√2)^L`. -/
theorem paper1_thm1_6_heisenberg_sup_bound {L : Nat} (hL : 1 ≤ L) (α : Real) :
    ‖P_RS L α‖ ^ 2 ≤ (2 : Real) ^ (L + 1) ∧
    ‖P_RS L α‖ ≤ Real.sqrt 2 * (Real.sqrt 2) ^ L := by
  have hpar := rudin_shapiro_parallelogram hL α
  have hQ_nn : 0 ≤ ‖Q_RS L α‖ ^ 2 := sq_nonneg _
  have hsq_le : ‖P_RS L α‖ ^ 2 ≤ (2 : Real) ^ (L + 1) := by linarith
  refine ⟨hsq_le, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (P_RS L α))]
  have hrhs : Real.sqrt 2 * (Real.sqrt 2) ^ L = Real.sqrt ((2 : Real) ^ (L + 1)) := by
    have hnn : 0 ≤ Real.sqrt 2 * (Real.sqrt 2) ^ L := by positivity
    rw [← Real.sqrt_sq hnn]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm L 2, pow_mul,
      Real.sq_sqrt (by norm_num), pow_succ']
  rw [hrhs]
  exact Real.sqrt_le_sqrt hsq_le

/-! ### Positive-Frequency Trigonometric Polynomials & Exact `L^4` Kurtosis `4 / 3` -/

/-- Inductive class of trigonometric polynomials on `ℝ` supported solely on strictly positive
    integer frequencies `k ≥ 1`. -/
inductive IsPosFreqPoly : (Real → Complex) → Prop
  | zero : IsPosFreqPoly (fun _ => 0)
  | single (k : Int) (hk : 1 ≤ k) (c : Complex) :
      IsPosFreqPoly (fun α => c * exp2piI ((k : Real) * α))
  | add {f g : Real → Complex} :
      IsPosFreqPoly f → IsPosFreqPoly g → IsPosFreqPoly (fun α => f α + g α)

lemma IsPosFreqPoly.continuous {f : Real → Complex} (hf : IsPosFreqPoly f) : Continuous f := by
  induction hf with
  | zero => exact continuous_const
  | single _ _ _ => exact continuous_const.mul (continuous_exp2piI_mul _)
  | add _ _ ihf ihg => exact ihf.add ihg

lemma IsPosFreqPoly.finset_sum {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (F : ι → Real → Complex) (hF : ∀ i ∈ S, IsPosFreqPoly (F i)) :
    IsPosFreqPoly (fun α => ∑ i ∈ S, F i α) := by
  induction S using Finset.induction_on with
  | empty => simpa using IsPosFreqPoly.zero
  | @insert i s hi ih =>
    have hsum : (fun α => ∑ j ∈ insert i s, F j α) =
        (fun α => F i α + ∑ j ∈ s, F j α) := by
      ext α; exact Finset.sum_insert hi
    rw [hsum]
    exact IsPosFreqPoly.add (hF i (Finset.mem_insert_self i s))
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))

lemma IsPosFreqPoly.mul_single {f : Real → Complex} (hf : IsPosFreqPoly f)
    (k : Int) (hk : 0 ≤ k) (d : Complex) :
    IsPosFreqPoly (fun α => f α * (d * exp2piI ((k : Real) * α))) := by
  induction hf with
  | zero =>
    have hz : (fun α : Real => (0 : Complex) * (d * exp2piI ((k : Real) * α))) = (fun _ => 0) := by
      ext α; simp
    rw [hz]; exact IsPosFreqPoly.zero
  | single k₁ hk₁ c =>
    have heq : (fun α : Real => (c * exp2piI ((k₁ : Real) * α)) * (d * exp2piI ((k : Real) * α))) =
        (fun α : Real => (c * d) * exp2piI (((k₁ + k : Int) : Real) * α)) := by
      ext α
      have hexp : exp2piI ((k₁ : Real) * α) * exp2piI ((k : Real) * α) =
          exp2piI (((k₁ + k : Int) : Real) * α) := by
        rw [← exp2piI_add]; congr 1; push_cast; ring
      calc (c * exp2piI ((k₁ : Real) * α)) * (d * exp2piI ((k : Real) * α))
          = (c * d) * (exp2piI ((k₁ : Real) * α) * exp2piI ((k : Real) * α)) := by ring
        _ = (c * d) * exp2piI (((k₁ + k : Int) : Real) * α) := by rw [hexp]
    rw [heq]
    exact IsPosFreqPoly.single (k₁ + k) (by omega) (c * d)
  | @add f₁ f₂ _ _ ih₁ ih₂ =>
    have heq : (fun α : Real => (f₁ α + f₂ α) * (d * exp2piI ((k : Real) * α))) =
        (fun α : Real => f₁ α * (d * exp2piI ((k : Real) * α)) +
          f₂ α * (d * exp2piI ((k : Real) * α))) := by
      ext α; ring
    rw [heq]
    exact IsPosFreqPoly.add ih₁ ih₂

lemma IsPosFreqPoly.mul {f g : Real → Complex} (hf : IsPosFreqPoly f) (hg : IsPosFreqPoly g) :
    IsPosFreqPoly (fun α => f α * g α) := by
  induction hg with
  | zero =>
    have hz : (fun α : Real => f α * (0 : Complex)) = (fun _ => 0) := by ext α; simp
    rw [hz]; exact IsPosFreqPoly.zero
  | single k hk d =>
    exact hf.mul_single k (by omega) d
  | @add g₁ g₂ _ _ ih₁ ih₂ =>
    have heq : (fun α : Real => f α * (g₁ α + g₂ α)) =
        (fun α : Real => f α * g₁ α + f α * g₂ α) := by ext α; ring
    rw [heq]
    exact IsPosFreqPoly.add ih₁ ih₂

lemma IsPosFreqPoly.integral_zero {f : Real → Complex} (hf : IsPosFreqPoly f) :
    (∫ α in (0 : Real)..1, f α) = 0 := by
  induction hf with
  | zero => simp
  | single k hk c =>
    rw [intervalIntegral.integral_const_mul, intervalIntegral_exp2piI_int,
      if_neg (by omega : k ≠ 0), mul_zero]
  | @add f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    rw [intervalIntegral.integral_add (hf₁.continuous.intervalIntegrable 0 1)
      (hf₂.continuous.intervalIntegrable 0 1), ih₁, ih₂, add_zero]

lemma IsPosFreqPoly.integral_conj_zero {f : Real → Complex} (hf : IsPosFreqPoly f) :
    (∫ α in (0 : Real)..1, starRingEnd Complex (f α)) = 0 := by
  induction hf with
  | zero => simp
  | single k hk c =>
    have hconj : (fun α : Real => starRingEnd Complex (c * exp2piI ((k : Real) * α))) =
        (fun α : Real => starRingEnd Complex c * exp2piI (((-k : Int) : Real) * α)) := by
      ext α; rw [map_mul, star_exp2piI]; congr 2; push_cast; ring
    rw [hconj, intervalIntegral.integral_const_mul, intervalIntegral_exp2piI_int,
      if_neg (by omega : (-k : Int) ≠ 0), mul_zero]
  | @add f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    have hconj : (fun α : Real => starRingEnd Complex (f₁ α + f₂ α)) =
        (fun α : Real => starRingEnd Complex (f₁ α) + starRingEnd Complex (f₂ α)) := by
      ext α; exact map_add _ _ _
    have hi₁ : IntervalIntegrable (fun α => starRingEnd Complex (f₁ α)) volume 0 1 :=
      (Complex.continuous_conj.comp hf₁.continuous).intervalIntegrable 0 1
    have hi₂ : IntervalIntegrable (fun α => starRingEnd Complex (f₂ α)) volume 0 1 :=
      (Complex.continuous_conj.comp hf₂.continuous).intervalIntegrable 0 1
    rw [hconj, intervalIntegral.integral_add hi₁ hi₂, ih₁, ih₂, add_zero]

lemma parseval_P_RS (L : Nat) :
    (∫ α in (0 : Real)..1, ‖P_RS L α‖ ^ 2) = (2 : Real) ^ L := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hn : ∀ α : Real,
      ((‖P_RS L α‖ ^ 2 : Real) : Complex) = P_RS L α * starRingEnd Complex (P_RS L α) :=
    fun α => ofReal_norm_sq_eq_mul_conj (P_RS L α)
  simp_rw [hn]
  have hexpand : ∀ α : Real,
      P_RS L α * starRingEnd Complex (P_RS L α) =
        ∑ m ∈ Finset.range (2 ^ L), ∑ n ∈ Finset.range (2 ^ L),
          ((f_RS m * f_RS n : Real) : Complex) *
            exp2piI ((((m : Int) - (n : Int) : Int) : Real) * α) := by
    intro α
    unfold P_RS
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [map_mul, Complex.conj_ofReal, star_exp2piI, ← neg_mul]
    have hexp : exp2piI ((m : Real) * α) * exp2piI (-(n : Real) * α) =
        exp2piI ((((m : Int) - (n : Int) : Int) : Real) * α) := by
      rw [← exp2piI_add]; congr 1; push_cast; ring
    simp only [Complex.ofReal_mul]
    rw [← hexp]; ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finset_sum]
  · have hterm : ∀ m ∈ Finset.range (2 ^ L),
        (∫ α in (0 : Real)..1,
          ∑ n ∈ Finset.range (2 ^ L),
            ((f_RS m * f_RS n : Real) : Complex) *
              exp2piI ((((m : Int) - (n : Int) : Int) : Real) * α)) = 1 := by
      intro m hm
      rw [intervalIntegral.integral_finset_sum]
      · rw [Finset.sum_eq_single m]
        · rw [intervalIntegral.integral_const_mul, intervalIntegral_exp2piI_int]
          simp only [sub_self, ↓reduceIte, mul_one]
          have hsq : f_RS m * f_RS m = 1 := by rw [← sq]; exact f_RS_sq m
          rw [hsq]; simp
        · intro n _ hne
          rw [intervalIntegral.integral_const_mul, intervalIntegral_exp2piI_int]
          have hnz : (m : Int) - (n : Int) ≠ 0 := by omega
          rw [if_neg hnz, mul_zero]
        · intro habs; exact False.elim (habs hm)
      · intro n _
        exact (continuous_const.mul (continuous_exp2piI_mul _)).intervalIntegrable 0 1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; rfl
  · intro m _
    apply Continuous.intervalIntegrable
    exact continuous_finset_sum _ (fun _ _ => continuous_const.mul (continuous_exp2piI_mul _))

/-- Exact unnormalized `L^4` integral `∫_0^1 ‖P_L(α)‖^4 dα = (4 / 3) · 4^L - (-2)^L / 3`
    for all `L ≥ 1` (`Paper 1` line 527). -/
lemma integral_P_RS_pow_four_eq : ∀ {L : Nat}, 1 ≤ L →
    (∫ α in (0 : Real)..1, ‖P_RS L α‖ ^ 4) =
      (4 / 3 : Real) * (4 : Real) ^ L - ((-2 : Real) ^ L) / 3 := by
  intro L hL
  obtain ⟨d, rfl⟩ : ∃ d, L = d + 1 := ⟨L - 1, by omega⟩
  induction d with
  | zero =>
    have hcast : ((∫ α in (0 : Real)..1, ‖P_RS 1 α‖ ^ 4 : Real) : Complex) = (6 : Complex) := by
      rw [← intervalIntegral.integral_ofReal]
      let Z : Real → Complex := fun α => exp2piI ((1 : Real) * α)
      have hZ_pos : IsPosFreqPoly Z := by
        simpa [Z] using IsPosFreqPoly.single 1 le_rfl 1
      have hZ2_pos : IsPosFreqPoly (fun α => (Z α) ^ 2) := by
        simpa only [sq] using hZ_pos.mul hZ_pos
      have hexp4 : ∀ α : Real,
          ((‖P_RS 1 α‖ ^ 4 : Real) : Complex) =
            6 + (4 : Complex) * Z α + (4 : Complex) * starRingEnd Complex (Z α) +
              (Z α) ^ 2 + starRingEnd Complex ((Z α) ^ 2) := by
        intro α
        have hzz : Z α * starRingEnd Complex (Z α) = 1 := by
          dsimp [Z]; rw [star_exp2piI, ← exp2piI_add, add_neg_cancel, exp2piI_zero]
        have hsq : ((‖P_RS 1 α‖ ^ 2 : Real) : Complex) =
            2 + Z α + starRingEnd Complex (Z α) := by
          rw [ofReal_norm_sq_eq_mul_conj, P_RS_one_eq, map_add, map_one]
          have h1 : exp2piI α = Z α := by dsimp [Z]; rw [one_mul]
          rw [h1]
          calc ((1 : Complex) + Z α) * ((1 : Complex) + starRingEnd Complex (Z α))
              = 1 + (Z α * starRingEnd Complex (Z α)) + Z α + starRingEnd Complex (Z α) := by ring
            _ = 2 + Z α + starRingEnd Complex (Z α) := by rw [hzz]; ring
        have h4 : ((‖P_RS 1 α‖ ^ 4 : Real) : Complex) = (((‖P_RS 1 α‖ ^ 2 : Real) : Complex)) ^ 2 := by
          push_cast; ring
        rw [h4, hsq, map_pow]
        calc ((2 : Complex) + Z α + starRingEnd Complex (Z α)) ^ 2
            = 4 + 2 * (Z α * starRingEnd Complex (Z α)) + (4 : Complex) * Z α +
                (4 : Complex) * starRingEnd Complex (Z α) +
                (Z α) ^ 2 + (starRingEnd Complex (Z α)) ^ 2 := by ring
          _ = 6 + (4 : Complex) * Z α + (4 : Complex) * starRingEnd Complex (Z α) +
                (Z α) ^ 2 + (starRingEnd Complex (Z α)) ^ 2 := by rw [hzz]; ring
      simp_rw [hexp4]
      have hcZ := hZ_pos.continuous
      have hcZ2 := hZ2_pos.continuous
      have hi1 : IntervalIntegrable (fun _ : Real => (6 : Complex)) volume 0 1 :=
        continuous_const.intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun α : Real => (4 : Complex) * Z α) volume 0 1 :=
        (continuous_const.mul hcZ).intervalIntegrable 0 1
      have hi3 : IntervalIntegrable
          (fun α : Real => (4 : Complex) * starRingEnd Complex (Z α)) volume 0 1 :=
        (continuous_const.mul (Complex.continuous_conj.comp hcZ)).intervalIntegrable 0 1
      have hi4 : IntervalIntegrable (fun α : Real => (Z α) ^ 2) volume 0 1 :=
        hcZ2.intervalIntegrable 0 1
      have hi5 : IntervalIntegrable
          (fun α : Real => starRingEnd Complex ((Z α) ^ 2)) volume 0 1 :=
        (Complex.continuous_conj.comp hcZ2).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add (((hi1.add hi2).add hi3).add hi4) hi5,
        intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
        intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        hZ_pos.integral_zero, hZ_pos.integral_conj_zero,
        hZ2_pos.integral_zero, hZ2_pos.integral_conj_zero]
      simp
    have hI1 : (∫ α in (0 : Real)..1, ‖P_RS 1 α‖ ^ 4) = 6 :=
      Complex.ofReal_injective (by simpa using hcast)
    rw [hI1]; norm_num
  | succ d ih =>
    set L := d + 1
    have hL1 : 1 ≤ L := by dsimp [L]; omega
    let Z : Real → Complex := fun α =>
      starRingEnd Complex (P_RS L α) * (exp2piI (((2 ^ L : Nat) : Real) * α) * Q_RS L α)
    have hZ_pos : IsPosFreqPoly Z := by
      have hZ_sum : Z = fun α : Real =>
          ∑ n ∈ Finset.range (2 ^ L), ∑ m ∈ Finset.range (2 ^ L),
            (((f_RS n * (-1 : Real) ^ (s11 m + bitAt (L - 1) m)) : Real) : Complex) *
              exp2piI ((((((2 ^ L : Nat) : Int) - (n : Int) + (m : Int) : Int)) : Real) * α) := by
        ext α
        change starRingEnd Complex (P_RS L α) * (exp2piI (((2 ^ L : Nat) : Real) * α) * Q_RS L α) = _
        unfold P_RS Q_RS
        rw [map_sum, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [map_mul, Complex.conj_ofReal, star_exp2piI, ← neg_mul]
        have hexp : exp2piI (-(n : Real) * α) *
            (exp2piI (((2 ^ L : Nat) : Real) * α) * exp2piI ((m : Real) * α)) =
            exp2piI ((((((2 ^ L : Nat) : Int) - (n : Int) + (m : Int) : Int)) : Real) * α) := by
          rw [← exp2piI_add, ← exp2piI_add]; congr 1; push_cast; ring
        rw [Complex.ofReal_mul, ← hexp]; ring
      rw [hZ_sum]
      refine IsPosFreqPoly.finset_sum _ _ (fun n hn => ?_)
      have hn_lt : n < 2 ^ L := Finset.mem_range.mp hn
      refine IsPosFreqPoly.finset_sum _ _ (fun m _ => ?_)
      exact IsPosFreqPoly.single (((2 ^ L : Nat) : Int) - (n : Int) + (m : Int)) (by omega) _
    have hZ2_pos : IsPosFreqPoly (fun α => (Z α) ^ 2) := by
      simpa only [sq] using hZ_pos.mul hZ_pos
    have hstep_complex :
        ((∫ α in (0 : Real)..1, ‖P_RS (L + 1) α‖ ^ 4 : Real) : Complex) =
          (((8 : Real) * (4 : Real) ^ L - 2 * (∫ α in (0 : Real)..1, ‖P_RS L α‖ ^ 4) : Real) : Complex) := by
      rw [← intervalIntegral.integral_ofReal]
      set c2 : Complex := (((2 : Real) ^ (L + 1) : Real) : Complex)
      have hexp4 : ∀ α : Real,
          ((‖P_RS (L + 1) α‖ ^ 4 : Real) : Complex) =
            ((((4 : Real) ^ (L + 1) + 2 * (2 : Real) ^ (L + 1) * ‖P_RS L α‖ ^ 2 -
              2 * ‖P_RS L α‖ ^ 4 : Real)) : Complex) +
            (2 * c2) * Z α + (2 * c2) * starRingEnd Complex (Z α) +
            (Z α) ^ 2 + starRingEnd Complex ((Z α) ^ 2) := by
        intro α
        have hrec := (rudin_shapiro_recursion hL1 α).1
        have hpar := rudin_shapiro_parallelogram hL1 α
        have hn : ∀ w : Complex, ((‖w‖ ^ 2 : Real) : Complex) = w * starRingEnd Complex w :=
          ofReal_norm_sq_eq_mul_conj
        set u := P_RS L α
        set v := exp2piI (((2 ^ L : Nat) : Real) * α) * Q_RS L α
        have hu_def : u = P_RS L α := rfl
        have hv_def : v = exp2piI (((2 ^ L : Nat) : Real) * α) * Q_RS L α := rfl
        have hv_norm : ‖v‖ ^ 2 = ‖Q_RS L α‖ ^ 2 := by
          rw [hv_def, norm_mul, norm_exp2piI, one_mul]
        have huv_sum : u * starRingEnd Complex u + v * starRingEnd Complex v = c2 := by
          rw [← hn u, ← hn v, hv_norm, ← Complex.ofReal_add, hpar]
        have hZ_def : starRingEnd Complex u * v = Z α := rfl
        have hZc_def : u * starRingEnd Complex v = starRingEnd Complex (Z α) := by
          rw [← hZ_def, map_mul (starRingEnd Complex) (starRingEnd Complex u) v,
            starRingEnd_self_apply]
        have hP2 : ((‖P_RS (L + 1) α‖ ^ 2 : Real) : Complex) =
            c2 + Z α + starRingEnd Complex (Z α) := by
          rw [hn (P_RS (L + 1) α), hrec, map_add]
          calc (u + v) * (starRingEnd Complex u + starRingEnd Complex v)
              = (u * starRingEnd Complex u + v * starRingEnd Complex v) +
                  (starRingEnd Complex u * v) + (u * starRingEnd Complex v) := by ring
            _ = c2 + Z α + starRingEnd Complex (Z α) := by rw [huv_sum, hZ_def, hZc_def]
        have hZ_norm : Z α * starRingEnd Complex (Z α) =
            ((‖P_RS L α‖ ^ 2 * ((2 : Real) ^ (L + 1) - ‖P_RS L α‖ ^ 2) : Real) : Complex) := by
          have h1 : Z α * starRingEnd Complex (Z α) =
              (u * starRingEnd Complex u) * (v * starRingEnd Complex v) := by
            rw [← hZ_def, ← hZc_def]; ring
          rw [h1, ← hn u, ← hn v, hv_norm]
          have hQ_eq : ‖Q_RS L α‖ ^ 2 = (2 : Real) ^ (L + 1) - ‖u‖ ^ 2 := by
            linarith only [hpar]
          rw [hQ_eq, hu_def, Complex.ofReal_mul]
        have h4 : ((‖P_RS (L + 1) α‖ ^ 4 : Real) : Complex) =
            (((‖P_RS (L + 1) α‖ ^ 2 : Real) : Complex)) ^ 2 := by push_cast; ring
        have hc2_sq : c2 ^ 2 = (((4 : Real) ^ (L + 1) : Real) : Complex) := by
          dsimp [c2]; push_cast
          rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
        rw [h4, hP2, map_pow]
        calc (c2 + Z α + starRingEnd Complex (Z α)) ^ 2
            = c2 ^ 2 + 2 * (Z α * starRingEnd Complex (Z α)) + (2 * c2) * Z α +
                (2 * c2) * starRingEnd Complex (Z α) + (Z α) ^ 2 +
                (starRingEnd Complex (Z α)) ^ 2 := by ring
          _ = ((((4 : Real) ^ (L + 1) + 2 * (2 : Real) ^ (L + 1) * ‖P_RS L α‖ ^ 2 -
                2 * ‖P_RS L α‖ ^ 4 : Real)) : Complex) +
              (2 * c2) * Z α + (2 * c2) * starRingEnd Complex (Z α) +
              (Z α) ^ 2 + (starRingEnd Complex (Z α)) ^ 2 := by
                rw [hc2_sq, hZ_norm]; push_cast; ring
      simp_rw [hexp4]
      have hcP : Continuous (P_RS L) :=
        continuous_finset_sum _ (fun _ _ => continuous_const.mul (continuous_exp2piI_mul _))
      have hc_real : Continuous (fun α : Real =>
          (4 : Real) ^ (L + 1) + 2 * (2 : Real) ^ (L + 1) * ‖P_RS L α‖ ^ 2 -
            2 * ‖P_RS L α‖ ^ 4) :=
        (continuous_const.add (continuous_const.mul ((continuous_norm.comp hcP).pow 2))).sub
          (continuous_const.mul ((continuous_norm.comp hcP).pow 4))
      have hcZ := hZ_pos.continuous
      have hcZ2 := hZ2_pos.continuous
      have hi1 : IntervalIntegrable
          (fun α : Real => ((((4 : Real) ^ (L + 1) + 2 * (2 : Real) ^ (L + 1) * ‖P_RS L α‖ ^ 2 -
            2 * ‖P_RS L α‖ ^ 4 : Real)) : Complex)) volume 0 1 :=
        (Complex.continuous_ofReal.comp hc_real).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun α : Real => (2 * c2) * Z α) volume 0 1 :=
        (continuous_const.mul hcZ).intervalIntegrable 0 1
      have hi3 : IntervalIntegrable
          (fun α : Real => (2 * c2) * starRingEnd Complex (Z α)) volume 0 1 :=
        (continuous_const.mul (Complex.continuous_conj.comp hcZ)).intervalIntegrable 0 1
      have hi4 : IntervalIntegrable (fun α : Real => (Z α) ^ 2) volume 0 1 :=
        hcZ2.intervalIntegrable 0 1
      have hi5 : IntervalIntegrable
          (fun α : Real => starRingEnd Complex ((Z α) ^ 2)) volume 0 1 :=
        (Complex.continuous_conj.comp hcZ2).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add (((hi1.add hi2).add hi3).add hi4) hi5,
        intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
        intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hZ_pos.integral_zero, hZ_pos.integral_conj_zero,
        hZ2_pos.integral_zero, hZ2_pos.integral_conj_zero,
        mul_zero, add_zero, add_zero, add_zero, add_zero,
        intervalIntegral.integral_ofReal]
      congr 1
      have hr1 : IntervalIntegrable (fun _ : Real => (4 : Real) ^ (L + 1)) volume 0 1 :=
        continuous_const.intervalIntegrable 0 1
      have hr2 : IntervalIntegrable
          (fun α : Real => (2 * (2 : Real) ^ (L + 1)) * ‖P_RS L α‖ ^ 2) volume 0 1 :=
        (continuous_const.mul ((continuous_norm.comp hcP).pow 2)).intervalIntegrable 0 1
      have hr3 : IntervalIntegrable (fun α : Real => 2 * ‖P_RS L α‖ ^ 4) volume 0 1 :=
        (continuous_const.mul ((continuous_norm.comp hcP).pow 4)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub (hr1.add hr2) hr3,
        intervalIntegral.integral_add hr1 hr2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, parseval_P_RS L]
      simp only [sub_zero, one_smul]
      have h2_4 : (2 : Real) ^ (L + 1) * (2 : Real) ^ L = 2 * (4 : Real) ^ L := by
        rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
      rw [pow_succ' (4 : Real) L, mul_assoc 2 ((2 : Real) ^ (L + 1)) ((2 : Real) ^ L), h2_4]
      ring
    have hstep := Complex.ofReal_injective hstep_complex
    change (∫ α in (0 : Real)..1, ‖P_RS (L + 1) α‖ ^ 4) = _
    rw [hstep, ih hL1]
    have hpow4 : (4 : Real) ^ (L + 1) = 4 * (4 : Real) ^ L := pow_succ' 4 L
    have hpow2 : (-2 : Real) ^ (L + 1) = (-2) * (-2 : Real) ^ L := pow_succ' (-2) L
    rw [hpow4, hpow2]
    ring

/-- **Paper 1, Theorem 1.6(1b) (Exact `L^4` Kurtosis `4 / 3`, Eq. (1.25b))**:
    For every integer `L ≥ 1`,
    `2^{-2L} ∫_0^1 ‖P_L(α)‖^4 dα = 4 / 3 - (-1)^L / (3 · 2^L)`. -/
theorem paper1_thm1_6_exact_L4_kurtosis {L : Nat} (hL : 1 ≤ L) :
    ((1 : Real) / ((2 : Real) ^ (2 * L))) * (∫ α in (0 : Real)..1, ‖P_RS L α‖ ^ 4) =
      (4 / 3 : Real) - ((-1 : Real) ^ L) / (3 * (2 : Real) ^ L) := by
  rw [integral_P_RS_pow_four_eq hL]
  have h2_2L : (2 : Real) ^ (2 * L) = (4 : Real) ^ L := by rw [pow_mul]; norm_num
  have h4_split : (4 : Real) ^ L = (2 : Real) ^ L * (2 : Real) ^ L := by
    rw [← mul_pow]; norm_num
  have hneg2 : (-2 : Real) ^ L = ((-1 : Real) ^ L) * (2 : Real) ^ L := by
    rw [← mul_pow]; norm_num
  have h2L_ne : (2 : Real) ^ L ≠ 0 := by positivity
  rw [h2_2L, h4_split, hneg2]
  field_simp [h2L_ne]
  ring

/-! ### Bond-Dimension-4 Borrow-Memory MPO & Rudin-Shapiro Major-Arc Annihilation (`Theorem 1.6(2)`) -/

/-- Next borrow bit `β_{j+1} = 1_{(m mod 2) + β_j > (t mod 2)}` in `{0, 1}`. -/
def rsNextBorrow (t m β_in : Nat) : Nat :=
  if (t % 2) < (m % 2) + β_in then 1 else 0

/-- Current difference bit `y_j = ((t mod 2) + 2 * β_{j+1}) - ((m mod 2) + β_j) ∈ {0, 1}`. -/
def rsCurrDiffBit (t m β_in : Nat) : Nat :=
  ((t % 2) + 2 * rsNextBorrow t m β_in) - ((m % 2) + β_in)

/-- Bond-dimension-4 local Rudin-Shapiro borrow-memory transfer matrix `R^{[t_j]}(b_j(m)) ∈ ℝ^{4×4}`
    on state index `s = 2 * β + y_{prev} ∈ Fin 4` (`β = s / 2`, `y_{prev} = s % 2`). -/
def rsBorrowTransferLocal (t m : Nat) : Matrix (Fin 4) (Fin 4) Real :=
  fun sOut sIn =>
    let β_in := sIn.1 / 2
    let y_prev := sIn.1 % 2
    let β_out := rsNextBorrow t m β_in
    let y_curr := rsCurrDiffBit t m β_in
    if sOut.1 = 2 * β_out + y_curr then (-1 : Real) ^ (y_prev * y_curr) else 0

/-- `L`-site bond-dimension-4 Rudin-Shapiro borrow-memory MPO chain `R_L(2N, m) ∈ ℝ^{4×4}`. -/
def rsBorrowMpoChain : Nat → Nat → Nat → Matrix (Fin 4) (Fin 4) Real
  | 0, _, _ => 1
  | L + 1, t, m => rsBorrowMpoChain L (t / 2) (m / 2) * rsBorrowTransferLocal t m

lemma rsNextBorrow_lt_two (t m β_in : Nat) : rsNextBorrow t m β_in < 2 := by
  unfold rsNextBorrow; split_ifs <;> decide

lemma rsCurrDiffBit_spec {t m β_in : Nat} (hβ : β_in < 2) :
    rsCurrDiffBit t m β_in < 2 ∧
    (m % 2) + β_in + rsCurrDiffBit t m β_in = (t % 2) + 2 * rsNextBorrow t m β_in := by
  unfold rsCurrDiffBit rsNextBorrow
  have ht : t % 2 < 2 := Nat.mod_lt t (by decide)
  have hm : m % 2 < 2 := Nat.mod_lt m (by decide)
  split_ifs <;> omega

/-- Exact multi-site contraction law for the bond-dimension-4 Rudin-Shapiro borrow-memory MPO
    (`L ≥ 1`). -/
theorem rsBorrowMpoChain_entry_eq : ∀ {L : Nat}, 1 ≤ L → ∀ (t m : Nat) (sOut sIn : Fin 4),
    rsBorrowMpoChain L t m sOut sIn =
      let β_in := sIn.1 / 2
      let y_prev := sIn.1 % 2
      let β_out := if t % (2 ^ L) < m % (2 ^ L) + β_in then 1 else 0
      let y := t % (2 ^ L) + (2 ^ L) * β_out - (m % (2 ^ L) + β_in)
      if sOut.1 = 2 * β_out + bitAt (L - 1) y then
        (-1 : Real) ^ (y_prev * bitAt 0 y + s11 y)
      else 0 := by
  intro L hL
  obtain ⟨d, rfl⟩ : ∃ d, L = d + 1 := ⟨L - 1, by omega⟩
  induction d with
  | zero =>
    intro t m sOut sIn
    simp only [rsBorrowMpoChain, Matrix.one_mul, pow_one, Nat.sub_self]
    unfold rsBorrowTransferLocal
    set β_in := sIn.1 / 2
    set y_prev := sIn.1 % 2
    have hβ_in : β_in < 2 := by dsimp [β_in]; have := sIn.2; omega
    rcases rsCurrDiffBit_spec (t := t) (m := m) hβ_in with ⟨hy_lt, _⟩
    set y := rsCurrDiffBit t m β_in
    have hb0 : bitAt 0 y = y := by unfold bitAt; simp; omega
    have hs11 : s11 y = 0 := by
      rw [s11_split y]
      have hd0 : y / 2 = 0 := by omega
      rw [hd0, s11_zero]; simp
    change (if sOut.1 = 2 * rsNextBorrow t m β_in + y then (-1 : Real) ^ (y_prev * y) else 0) =
      if sOut.1 = 2 * rsNextBorrow t m β_in + bitAt 0 y then
        (-1 : Real) ^ (y_prev * bitAt 0 y + s11 y)
      else 0
    rw [hb0, hs11, add_zero]
  | succ d ih =>
    intro t m sOut sIn
    set L' := d + 1
    have hL'1 : 1 ≤ L' := by dsimp [L']; omega
    change (rsBorrowMpoChain L' (t / 2) (m / 2) * rsBorrowTransferLocal t m) sOut sIn = _
    rw [Matrix.mul_apply]
    set β_in := sIn.1 / 2
    set y_prev := sIn.1 % 2
    have hβ_in : β_in < 2 := by dsimp [β_in]; have := sIn.2; omega
    set β₁ := rsNextBorrow t m β_in
    set y₀ := rsCurrDiffBit t m β_in
    have hβ₁ : β₁ < 2 := rsNextBorrow_lt_two t m β_in
    rcases rsCurrDiffBit_spec (t := t) (m := m) hβ_in with ⟨hy₀_lt, hy₀_eq⟩
    let sMid₀ : Fin 4 := ⟨2 * β₁ + y₀, by omega⟩
    rw [Fintype.sum_eq_single sMid₀]
    · have hloc : rsBorrowTransferLocal t m sMid₀ sIn = (-1 : Real) ^ (y_prev * y₀) := by
        unfold rsBorrowTransferLocal
        dsimp [sMid₀, β₁, y₀, β_in, y_prev]
        rw [if_pos rfl]
      rw [hloc, ih hL'1 (t / 2) (m / 2) sOut sMid₀]
      have hmid_div : sMid₀.1 / 2 = β₁ := by dsimp [sMid₀]; omega
      have hmid_mod : sMid₀.1 % 2 = y₀ := by dsimp [sMid₀]; omega
      dsimp only
      rw [hmid_div, hmid_mod]
      set P := 2 ^ L'
      have hP_pos : 0 < P := Nat.two_pow_pos L'
      have hpow_succ : 2 ^ (L' + 1) = 2 * P := pow_succ' 2 L'
      have ht_mod : t % (2 * P) = (t % 2) + 2 * ((t / 2) % P) := mod_two_mul_eq t P hP_pos
      have hm_mod : m % (2 * P) = (m % 2) + 2 * ((m / 2) % P) := mod_two_mul_eq m P hP_pos
      set qt := (t / 2) % P
      set qm := (m / 2) % P
      have hqt : qt < P := Nat.mod_lt (t / 2) hP_pos
      have hqm : qm < P := Nat.mod_lt (m / 2) hP_pos
      have hβ_eq : (if t % (2 ^ (L' + 1)) < m % (2 ^ (L' + 1)) + β_in then 1 else 0) =
          (if qt < qm + β₁ then 1 else 0) := by
        rw [hpow_succ, ht_mod, hm_mod]
        dsimp [β₁, y₀] at hy₀_eq ⊢
        split_ifs <;> omega
      set β_out := if qt < qm + β₁ then 1 else 0
      set y' := qt + P * β_out - (qm + β₁)
      have hy_eq : t % (2 ^ (L' + 1)) + (2 ^ (L' + 1)) * β_out - (m % (2 ^ (L' + 1)) + β_in) =
          y₀ + 2 * y' := by
        rw [hpow_succ, ht_mod, hm_mod]
        dsimp [y', β_out, qt, qm] at *
        split_ifs at * <;> omega
      simp only [hβ_eq]
      change (if sOut.1 = 2 * β_out + bitAt (L' - 1) y' then
          (-1 : Real) ^ (y₀ * bitAt 0 y' + s11 y') else 0) * (-1 : Real) ^ (y_prev * y₀) =
        if sOut.1 = 2 * β_out + bitAt ((L' + 1) - 1)
            (t % (2 ^ (L' + 1)) + (2 ^ (L' + 1)) * β_out - (m % (2 ^ (L' + 1)) + β_in))
        then (-1 : Real) ^ (y_prev * bitAt 0
            (t % (2 ^ (L' + 1)) + (2 ^ (L' + 1)) * β_out - (m % (2 ^ (L' + 1)) + β_in)) +
            s11 (t % (2 ^ (L' + 1)) + (2 ^ (L' + 1)) * β_out - (m % (2 ^ (L' + 1)) + β_in)))
        else 0
      rw [hy_eq]
      have hy_div : (y₀ + 2 * y') / 2 = y' := by omega
      have hy_mod : (y₀ + 2 * y') % 2 = y₀ := by omega
      have hbit_top : bitAt ((L' + 1) - 1) (y₀ + 2 * y') = bitAt (L' - 1) y' := by
        have hsub : (L' + 1) - 1 = (L' - 1) + 1 := by omega
        rw [hsub, bitAt_succ, hy_div]
      have hbit0 : bitAt 0 (y₀ + 2 * y') = y₀ := by
        rw [bitAt_zero, hy_mod]
      have hs11_y : s11 (y₀ + 2 * y') = y₀ * bitAt 0 y' + s11 y' := by
        rw [s11_split (y₀ + 2 * y'), hy_mod, hy_div, ← bitAt_zero]
      rw [hbit_top, hbit0, hs11_y]
      split_ifs
      · rw [← pow_add]; congr 1; ring
      · ring
    · intro sMid hne
      unfold rsBorrowTransferLocal
      have hneq_val : sMid.1 ≠ 2 * β₁ + y₀ := fun h => hne (Fin.ext h)
      dsimp [β₁, y₀, β_in] at hneq_val ⊢
      rw [if_neg hneq_val, mul_zero]

/-- **Paper 1, Theorem 1.6(2a) (Exact Bond-Dimension-4 Borrow-Memory MPO Representation)**:
    For every `L ≥ 1`, `twoN < 2^L`, and `m < 2^L`, contracting `rsBorrowMpoChain L twoN m` from
    initial state `0` (`β_0 = 0, y_{-1} = 0`) into final zero-borrow states `{0, 1}` (`β_L = 0`)
    yields identically `f_RS(2N - m)` for `m ≤ 2N` (and `0` for `m > 2N`). -/
theorem paper1_thm1_6_bond_dim_four_borrow_mpo {L twoN m : Nat}
    (hL : 1 ≤ L) (htwoN : twoN < 2 ^ L) (hm : m < 2 ^ L) :
    rsBorrowMpoChain L twoN m 0 0 + rsBorrowMpoChain L twoN m 1 0 =
      if m ≤ twoN then f_RS (twoN - m) else 0 := by
  rw [rsBorrowMpoChain_entry_eq hL twoN m 0 0, rsBorrowMpoChain_entry_eq hL twoN m 1 0]
  have ht_mod : twoN % (2 ^ L) = twoN := Nat.mod_eq_of_lt htwoN
  have hm_mod : m % (2 ^ L) = m := Nat.mod_eq_of_lt hm
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_div, Nat.zero_mod, add_zero, zero_mul,
    ht_mod, hm_mod]
  by_cases hle : m ≤ twoN
  · rw [if_pos hle]
    have hnot_lt : ¬ (twoN < m) := by omega
    simp only [hnot_lt, ↓reduceIte, mul_zero, add_zero]
    have hbit : bitAt (L - 1) (twoN - m) < 2 := bitAt_lt_two _ _
    unfold f_RS
    interval_cases (bitAt (L - 1) (twoN - m)) <;> simp
  · rw [if_neg hle]
    have hlt : twoN < m := by omega
    simp only [hlt, ↓reduceIte, mul_one]
    have hbit : bitAt (L - 1) (twoN + 2 ^ L - m) < 2 := bitAt_lt_two _ _
    interval_cases (bitAt (L - 1) (twoN + 2 ^ L - m)) <;> simp

/-- Rudin-Shapiro prime exponential sum `S_RS(α) = ∑_{1 ≤ n < 2N} Λ(n) f_RS(n) e(n α)`. -/
noncomputable def S_RS (twoN : Nat) (α : Real) : Complex :=
  ∑ n ∈ Finset.Ico 1 twoN, ((Λ n * f_RS n : Real) : Complex) * exp2piI ((n : Real) * α)

/-- Reflected Rudin-Shapiro prime exponential sum `S̃_{RS, 2N}(α)` represented via the
    bond-dimension-4 borrow-memory MPO (`Paper 1` Theorem 1.6(2)). -/
noncomputable def S_RS_borrow (L twoN : Nat) (α : Real) : Complex :=
  ∑ m ∈ Finset.Ico 1 twoN,
    ((Λ m * (rsBorrowMpoChain L twoN m 0 0 + rsBorrowMpoChain L twoN m 1 0) : Real) : Complex) *
      exp2piI ((m : Real) * α)

/-- **Paper 1, Theorem 1.6(2b) (Rudin-Shapiro Borrow-MPO Circle-Method Duality)**:
    For every `L ≥ 1` and `twoN < 2^L`,
    `R(2N) = ∫_0^1 S̃_{RS, 2N}(α) S_RS(α) e(-2N α) dα`. -/
theorem paper1_thm1_6_rudin_shapiro_circle_duality {L twoN : Nat}
    (hL : 1 ≤ L) (htwoN : twoN < 2 ^ L) :
    ((R_goldbach twoN : Real) : Complex) =
      ∫ α in (0 : Real)..1,
        S_RS_borrow L twoN α * S_RS twoN α * exp2piI (-(twoN : Real) * α) := by
  unfold S_RS_borrow S_RS R_goldbach
  rw [circle_bilinear_goldbach_convolution twoN
    (fun m => Λ m * (rsBorrowMpoChain L twoN m 0 0 + rsBorrowMpoChain L twoN m 1 0))
    (fun n => Λ n * f_RS n)]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  have hmlt : m < twoN := (Finset.mem_Ico.mp hm).2
  rw [paper1_thm1_6_bond_dim_four_borrow_mpo hL htwoN (lt_trans hmlt htwoN),
    if_pos (le_of_lt hmlt)]
  have hsq : f_RS (twoN - m) * f_RS (twoN - m) = 1 := by rw [← sq]; exact f_RS_sq _
  calc Λ m * Λ (twoN - m)
      = (Λ m * Λ (twoN - m)) * (f_RS (twoN - m) * f_RS (twoN - m)) := by rw [hsq, mul_one]
    _ = Λ m * f_RS (twoN - m) * (Λ (twoN - m) * f_RS (twoN - m)) := by ring

lemma parseval_S_RS_borrow_le {L twoN : Nat} (hL : 1 ≤ L) (htwoN : twoN < 2 ^ L) :
    (∫ α in (0 : Real)..1, ‖S_RS_borrow L twoN α‖ ^ 2) ≤
      Real.log (twoN : Real) * (∑ m ∈ Finset.Ico 1 twoN, Λ m) := by
  have heq_sum : (∫ α in (0 : Real)..1, ‖S_RS_borrow L twoN α‖ ^ 2) =
      ∑ m ∈ Finset.Ico 1 twoN, (Λ m) ^ 2 := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    have hn : ∀ α : Real,
        ((‖S_RS_borrow L twoN α‖ ^ 2 : Real) : Complex) =
          S_RS_borrow L twoN α * starRingEnd Complex (S_RS_borrow L twoN α) :=
      fun α => ofReal_norm_sq_eq_mul_conj (S_RS_borrow L twoN α)
    simp_rw [hn]
    have hcoeff : ∀ m ∈ Finset.Ico 1 twoN,
        rsBorrowMpoChain L twoN m 0 0 + rsBorrowMpoChain L twoN m 1 0 = f_RS (twoN - m) := by
      intro m hm
      have hmlt : m < twoN := (Finset.mem_Ico.mp hm).2
      rw [paper1_thm1_6_bond_dim_four_borrow_mpo hL htwoN (lt_trans hmlt htwoN),
        if_pos (le_of_lt hmlt)]
    have hexpand : ∀ α : Real,
        S_RS_borrow L twoN α * starRingEnd Complex (S_RS_borrow L twoN α) =
          ∑ m ∈ Finset.Ico 1 twoN, ∑ n ∈ Finset.Ico 1 twoN,
            (((Λ m * f_RS (twoN - m)) * (Λ n * f_RS (twoN - n)) : Real) : Complex) *
              exp2piI ((((m : Int) - (n : Int) : Int) : Real) * α) := by
      intro α
      unfold S_RS_borrow
      have hS : (∑ m ∈ Finset.Ico 1 twoN,
          ((Λ m * (rsBorrowMpoChain L twoN m 0 0 + rsBorrowMpoChain L twoN m 1 0) : Real) : Complex) *
            exp2piI ((m : Real) * α)) =
          ∑ m ∈ Finset.Ico 1 twoN,
            ((Λ m * f_RS (twoN - m) : Real) : Complex) * exp2piI ((m : Real) * α) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [hcoeff m hm]
      rw [hS, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [map_mul, Complex.conj_ofReal, star_exp2piI, ← neg_mul]
      have hexp : exp2piI ((m : Real) * α) * exp2piI (-(n : Real) * α) =
          exp2piI ((((m : Int) - (n : Int) : Int) : Real) * α) := by
        rw [← exp2piI_add]; congr 1; push_cast; ring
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
          have hsq : ((f_RS (twoN - m) : Real) : Complex) ^ 2 = 1 := by
            exact_mod_cast f_RS_sq (twoN - m)
          calc (Λ m : Complex) * (f_RS (twoN - m) : Complex) *
                  ((Λ m : Complex) * (f_RS (twoN - m) : Complex))
              = ((Λ m : Complex) ^ 2) * ((f_RS (twoN - m) : Complex) ^ 2) := by ring
            _ = (Λ m : Complex) ^ 2 := by rw [hsq, mul_one]
        · intro n _ hne
          rw [intervalIntegral.integral_const_mul, intervalIntegral_exp2piI_int]
          have hnz : (m : Int) - (n : Int) ≠ 0 := by omega
          rw [if_neg hnz, mul_zero]
        · intro habs; exact False.elim (habs hm)
      · intro n _
        exact (continuous_const.mul (continuous_exp2piI_mul _)).intervalIntegrable 0 1
    · intro m _
      apply Continuous.intervalIntegrable
      exact continuous_finset_sum _ (fun _ _ => continuous_const.mul (continuous_exp2piI_mul _))
  rw [heq_sum]
  exact (parseval_S_carry_eq L twoN).2

/-- **Paper 1, Theorem 1.6(2c) (Rudin-Shapiro Polynomial Rational-Arc Annihilation)**:
    Across `𝔐(Q, Δ) ∩ [0, 1]`, any uniform bound `‖S_RS(α)‖ ≤ M_RS` yields
    `‖∫_{𝔐(Q, Δ)} S̃_{RS, 2N} S_RS e(-2N α) dα‖ ≤ √(log(2N) * ψ(2N) * Q * Δ / N) * M_RS`. -/
theorem paper1_thm1_6_rudin_shapiro_polynomial_arc_annihilation
    {L Q N : Nat} (hL : 1 ≤ L) (htwoN : 2 * N < 2 ^ L) (hN : 1 ≤ N)
    {Delta M_RS : Real} (hD : 0 ≤ Delta) (hM_nn : 0 ≤ M_RS)
    (hRS : ∀ α ∈ rationalArcUnion Q N Delta, ‖S_RS (2 * N) α‖ ≤ M_RS) :
    ‖∫ α in rationalArcUnion Q N Delta,
        S_RS_borrow L (2 * N) α * S_RS (2 * N) α * exp2piI (-((2 * N : Nat) : Real) * α)‖ ≤
      Real.sqrt (Real.log ((2 * N : Nat) : Real) * (∑ m ∈ Finset.Ico 1 (2 * N), Λ m)) *
        Real.sqrt (((Q : Real) * Delta) / (N : Real)) * M_RS := by
  set A := rationalArcUnion Q N Delta
  have hA_meas : MeasurableSet A := measurableSet_rationalArcUnion Q N Delta
  have hA_sub : A ⊆ Set.Icc (0 : Real) 1 := Set.inter_subset_right
  have hc_bor : Continuous (S_RS_borrow L (2 * N)) :=
    continuous_finset_sum _ (fun _ _ => continuous_const.mul (continuous_exp2piI_mul _))
  have hc_rs : Continuous (S_RS (2 * N)) :=
    continuous_finset_sum _ (fun _ _ => continuous_const.mul (continuous_exp2piI_mul _))
  have hint_prod : IntegrableOn
      (fun α : Real => ‖S_RS_borrow L (2 * N) α‖ * M_RS) A volume :=
    (((continuous_norm.comp hc_bor).mul continuous_const).integrableOn_Icc).mono_set hA_sub
  have hint_lhs : IntegrableOn
      (fun α : Real => ‖S_RS_borrow L (2 * N) α * S_RS (2 * N) α *
        exp2piI (-((2 * N : Nat) : Real) * α)‖) A volume :=
    ((continuous_norm.comp
      ((hc_bor.mul hc_rs).mul (continuous_exp2piI_mul _))).integrableOn_Icc).mono_set hA_sub
  have h1 : ‖∫ α in A, S_RS_borrow L (2 * N) α * S_RS (2 * N) α *
      exp2piI (-((2 * N : Nat) : Real) * α)‖ ≤
      (∫ α in A, ‖S_RS_borrow L (2 * N) α‖) * M_RS := by
    calc ‖∫ α in A, S_RS_borrow L (2 * N) α * S_RS (2 * N) α *
            exp2piI (-((2 * N : Nat) : Real) * α)‖
        ≤ ∫ α in A, ‖S_RS_borrow L (2 * N) α * S_RS (2 * N) α *
            exp2piI (-((2 * N : Nat) : Real) * α)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ α in A, ‖S_RS_borrow L (2 * N) α‖ * M_RS := by
          apply setIntegral_mono_on hint_lhs hint_prod hA_meas
          intro α hα
          rw [norm_mul, norm_mul, norm_exp2piI, mul_one]
          exact mul_le_mul_of_nonneg_left (hRS α hα) (norm_nonneg _)
      _ = (∫ α in A, ‖S_RS_borrow L (2 * N) α‖) * M_RS := integral_mul_right _ _
  have hcs := setIntegral_norm_le_sqrt_l2_mul_meas hc_bor hA_meas hA_sub
  have hpars := parseval_S_RS_borrow_le hL htwoN
  have hvol := rationalArcUnion_volume_le Q N hN hD
  have hE_nn : 0 ≤ ∫ α in (0 : Real)..1, ‖S_RS_borrow L (2 * N) α‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have hcs2 : Real.sqrt ((∫ α in (0 : Real)..1, ‖S_RS_borrow L (2 * N) α‖ ^ 2) * (volume A).toReal) ≤
      Real.sqrt (Real.log ((2 * N : Nat) : Real) * (∑ m ∈ Finset.Ico 1 (2 * N), Λ m)) *
        Real.sqrt (((Q : Real) * Delta) / (N : Real)) := by
    rw [Real.sqrt_mul hE_nn]
    exact mul_le_mul (Real.sqrt_le_sqrt hpars) (Real.sqrt_le_sqrt hvol)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_right (hcs.trans hcs2) hM_nn)

end GoldbachZfcReduction
