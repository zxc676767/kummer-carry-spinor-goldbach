/-
Paper 1, Module 1: Complete Lean 4 Formalization of Paper 1 Theorem 1.1 (`Section 2`):
Direct-Sum Rank Barrier, Bond-Dimension-2 Spinor Carry-MPO, and `2^k` Walsh Parity Annihilation.

Formalizes in the Lean 4 v4.15.0 + Mathlib4 kernel with zero `sorry`, zero `axiom`, zero `opaque`,
and zero `native_decide`:
  1. Theorem 1.1(1) — Direct-sum rank barrier (`Paper 1` Section 2, `thm:mpo`(1)):
       `matrixFinrank_directSumKernel_le` (`rank(Vᵀ M V) ≤ 2L`),
       `matrixFinrank_goldbachPairingMatrix` (`rank(G_{2N}) = 2N - 1`),
       `two_mul_clog_add_one_lt_two_mul_sub_one` (`2 * (⌈log_2(2N)⌉ + 1) < 2N - 1` for all `N ≥ 6`),
       and `paper1_thm1_1_direct_sum_rank_barrier` (`Vᵀ M V ≠ G_{2N}` for all `M` and `2N ≥ 12`).
  2. Theorem 1.1(2) — Exact bond-dimension-2 spinor Carry-MPO (`Paper 1` Eqs. (1.8)–(1.9)):
       `carryTransferLocal` (`T^{[0]}` and `T^{[1]}` on `ℂ²_carry` / `ℝ²_carry`),
       `carryMpoChain_entry_eq_indicator` (exact multi-site full-adder contraction),
       `carryMpoChain_zero_zero_eq_goldbach_indicator`, and
       `paper1_thm1_1_bond_dim_two_carry_mpo` (`R_odd(2N)` equals the Carry-MPO contraction).
  3. Theorem 1.1(3) — Bond-dimension-1 carry freeze at `2N = 2^k` & Walsh-Hadamard parity laws
       (`Paper 1` Eq. (1.10)):
       `carryMpo_pow_two_internal_carry_freeze`,
       `paper1_thm1_1_walsh_goldbach_pow_two` (`R_odd(2^k) = (1 / 2^(k-1)) ∑_S (-1)^|S| f̂_W(S)^2`),
       and `paper1_thm1_1_odd_hamming_walsh_zero` (reflection-symmetric sequences vanish on all
       odd Hamming-weight Walsh modes).
-/
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
open ArithmeticFunction

namespace GoldbachZfcReduction

/-! ### Core Binary & Goldbach Definitions of Paper 1 (Eq. (1.1)) -/

/-- `j`-th base-2 bit `b_j(n) ∈ {0, 1}` of a natural number `n`. -/
def bitAt (j n : Nat) : Nat := (n / (2 ^ j)) % 2

lemma bitAt_zero (n : Nat) : bitAt 0 n = n % 2 := by
  simp [bitAt]

lemma bitAt_succ (j n : Nat) : bitAt (j + 1) n = bitAt j (n / 2) := by
  simp only [bitAt, pow_succ', Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ j)]

lemma bitAt_lt_two (j n : Nat) : bitAt j n < 2 := by
  unfold bitAt; omega

/-- Classical unrestricted von Mangoldt Goldbach representation function `R(2N)` (`Eq. (1.1)`). -/
noncomputable def R_goldbach (twoN : Nat) : Real :=
  ∑ m ∈ Finset.Ico 1 twoN, (Λ m) * (Λ (twoN - m))

/-- Odd-summand von Mangoldt Goldbach representation function `R_odd(2N)` (`Eq. (1.1)`). -/
noncomputable def R_odd_goldbach (twoN : Nat) : Real :=
  ∑ m ∈ (Finset.Ico 1 twoN).filter (fun m => m % 2 = 1 ∧ (twoN - m) % 2 = 1),
    (Λ m) * (Λ (twoN - m))

/-! ### Part 1: Theorem 1.1(1) — Direct-Sum Rank Barrier on `ℂ^{2L}` -/

/-- Column-space rank `dim_ℂ (range A.mulVecLin)` of a complex matrix `A`. -/
noncomputable def matrixFinrank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n Complex) : Nat :=
  Module.finrank Complex (LinearMap.range A.mulVecLin)

/-- Direct-sum bit embedding matrix `V ∈ ℂ^{(L × 2) × (2N - 1)}` whose `m`-th column (`1 ≤ m ≤ 2N - 1`)
    is `v⃗(m) = ⨁_{j=0}^{L-1} |b_j(m)⟩`. -/
noncomputable def directSumEmbed (L N : Nat) : Matrix (Fin L × Fin 2) (Fin (2 * N - 1)) Complex :=
  fun jb col => if bitAt jb.1 (col.1 + 1) = jb.2.1 then 1 else 0

/-- Direct-sum bilinear kernel matrix `K_M(m, n) = v⃗(m)ᵀ M v⃗(n)` (`Vᵀ M V`). -/
noncomputable def directSumKernel {L N : Nat}
    (M : Matrix (Fin L × Fin 2) (Fin L × Fin 2) Complex) :
    Matrix (Fin (2 * N - 1)) (Fin (2 * N - 1)) Complex :=
  (directSumEmbed L N).transpose * M * (directSumEmbed L N)

/-- Anti-diagonal Goldbach pairing matrix `G_{2N}(m, n) = 1_{m + n = 2N}` on `{1, ..., 2N - 1}²`. -/
noncomputable def goldbachPairingMatrix (N : Nat) :
    Matrix (Fin (2 * N - 1)) (Fin (2 * N - 1)) Complex :=
  fun r c => if (r.1 + 1) + (c.1 + 1) = 2 * N then 1 else 0

/-- For any `M ∈ ℂ^{(2L) × (2L)}`, `rank(K_M) ≤ 2L`. -/
theorem matrixFinrank_directSumKernel_le {L N : Nat}
    (M : Matrix (Fin L × Fin 2) (Fin L × Fin 2) Complex) :
    matrixFinrank (directSumKernel (L := L) (N := N) M) ≤ 2 * L := by
  unfold matrixFinrank directSumKernel
  rw [Matrix.mul_assoc]
  set A := (directSumEmbed L N).transpose
  set B := M * directSumEmbed L N
  have hrange : LinearMap.range (A * B).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    refine ⟨B.mulVecLin v, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  have hmono : Module.finrank Complex (LinearMap.range (A * B).mulVecLin) ≤
      Module.finrank Complex (LinearMap.range A.mulVecLin) :=
    Submodule.finrank_mono hrange
  have hle : Module.finrank Complex (LinearMap.range A.mulVecLin) ≤
      Module.finrank Complex (Fin L × Fin 2 → Complex) :=
    LinearMap.finrank_range_le A.mulVecLin
  have hdim : Module.finrank Complex (Fin L × Fin 2 → Complex) = 2 * L := by
    rw [Module.finrank_pi (R := Complex), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  omega

/-- The Goldbach pairing matrix `G_{2N}` has full rank `2N - 1`. -/
theorem matrixFinrank_goldbachPairingMatrix (N : Nat) :
    matrixFinrank (goldbachPairingMatrix N) = 2 * N - 1 := by
  unfold matrixFinrank
  have hsurj : Function.Surjective (goldbachPairingMatrix N).mulVecLin := by
    intro y
    refine ⟨fun c => y ⟨(2 * N - 2) - c.1, by have := c.2; omega⟩, ?_⟩
    ext r
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, goldbachPairingMatrix]
    let c0 : Fin (2 * N - 1) := ⟨(2 * N - 2) - r.1, by have := r.2; omega⟩
    rw [Finset.sum_eq_single c0]
    · have hcond : (r.1 + 1) + (c0.1 + 1) = 2 * N := by
        have hr : r.1 < 2 * N - 1 := r.2
        dsimp [c0]; omega
      rw [if_pos hcond, one_mul]
      congr 1
      ext
      have hr : r.1 < 2 * N - 1 := r.2
      dsimp [c0]; omega
    · intro c _ hne
      have hcond : (r.1 + 1) + (c.1 + 1) ≠ 2 * N := by
        intro heq
        apply hne
        ext
        have hr : r.1 < 2 * N - 1 := r.2
        dsimp [c0]; omega
      rw [if_neg hcond, zero_mul]
    · intro habs
      exact False.elim (habs (Finset.mem_univ c0))
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi (R := Complex),
    Fintype.card_fin]

lemma two_mul_add_one_lt_pow_pred : ∀ k : Nat, 5 ≤ k → 2 * (k + 1) < 2 ^ (k - 1) := by
  intro k hk
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 5 := ⟨k - 5, by omega⟩
  induction d with
  | zero => decide
  | succ d ih =>
    have hd5 : 5 ≤ d + 5 := by omega
    have hprev := ih hd5
    have hpow : 2 ^ ((d + 1 + 5) - 1) = 2 * 2 ^ ((d + 5) - 1) := by
      have he1 : (d + 1 + 5) - 1 = ((d + 5) - 1) + 1 := by omega
      rw [he1, pow_succ']
    omega

/-- Exact growth inequality `2 * (⌈log_2(2N)⌉ + 1) < 2N - 1` for every `N ≥ 6` (`2N ≥ 12`). -/
theorem two_mul_clog_add_one_lt_two_mul_sub_one {N : Nat} (hN : 6 ≤ N) :
    2 * (Nat.clog 2 (2 * N) + 1) < 2 * N - 1 := by
  set k := Nat.clog 2 (2 * N)
  by_cases hk4 : k ≤ 4
  · omega
  · have hk5 : 5 ≤ k := by omega
    have hpow_lt : 2 ^ (k - 1) < 2 * N := by
      by_contra hge
      push_neg at hge
      have hle : k ≤ k - 1 := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp hge
      omega
    have hexp : 2 * (k + 1) < 2 ^ (k - 1) := two_mul_add_one_lt_pow_pred k hk5
    omega

/-- **Paper 1, Theorem 1.1(1) (Direct-Sum Rank Barrier)**:
    With `L = ⌈log_2(2N)⌉ + 1`, for every integer `N ≥ 6` (`2N ≥ 12`) and every matrix
    `M ∈ ℂ^{(2L) × (2L)}`, `rank(K_M) ≤ 2L < 2N - 1 = rank(G_{2N})`, and in particular
    `G_{2N}` admits no bilinear representation `Vᵀ M V` on `ℂ^{2L}`. -/
theorem paper1_thm1_1_direct_sum_rank_barrier {N : Nat} (hN : 6 ≤ N)
    (M : Matrix (Fin (Nat.clog 2 (2 * N) + 1) × Fin 2)
                (Fin (Nat.clog 2 (2 * N) + 1) × Fin 2) Complex) :
    let L := Nat.clog 2 (2 * N) + 1
    matrixFinrank (directSumKernel (L := L) (N := N) M) ≤ 2 * L ∧
    matrixFinrank (goldbachPairingMatrix N) = 2 * N - 1 ∧
    directSumKernel (L := L) (N := N) M ≠ goldbachPairingMatrix N := by
  intro L
  refine ⟨matrixFinrank_directSumKernel_le M, matrixFinrank_goldbachPairingMatrix N, ?_⟩
  intro heq
  have h1 := matrixFinrank_directSumKernel_le (L := L) (N := N) M
  rw [heq, matrixFinrank_goldbachPairingMatrix N] at h1
  have h2 : 2 * L < 2 * N - 1 := two_mul_clog_add_one_lt_two_mul_sub_one hN
  omega

/-! ### Part 2: Theorem 1.1(2) — Exact Bond-Dimension-2 Spinor Carry-MPO -/

/-- Local `2 × 2` carry transfer operator `T^{[t]}(b_m, b_n)` acting on the `2`-dimensional
    auxiliary carry space (`Paper 1` Eq. (1.8)). -/
def carryTransferLocal (t bm bn : Nat) : Matrix (Fin 2) (Fin 2) Real :=
  fun cNext cIn =>
    if (bm % 2) + (bn % 2) + cIn.1 = (t % 2) + 2 * cNext.1 then 1 else 0

/-- Explicit `2 × 2` entry match with `T^{[0]}` in `Paper 1` Eq. (1.8) for `bm, bn ∈ {0, 1}`. -/
theorem carryTransferLocal_zero_matrix {bm bn : Nat} (hbm : bm < 2) (hbn : bn < 2) :
    carryTransferLocal 0 bm bn =
      !![(if bm = 0 ∧ bn = 0 then (1 : Real) else 0), 0;
         (if bm = 1 ∧ bn = 1 then (1 : Real) else 0),
         (if (bm = 0 ∧ bn = 1) ∨ (bm = 1 ∧ bn = 0) then (1 : Real) else 0)] := by
  ext i j
  interval_cases bm <;> interval_cases bn <;> fin_cases i <;> fin_cases j <;>
    simp [carryTransferLocal]

/-- Explicit `2 × 2` entry match with `T^{[1]}` in `Paper 1` Eq. (1.8) for `bm, bn ∈ {0, 1}`. -/
theorem carryTransferLocal_one_matrix {bm bn : Nat} (hbm : bm < 2) (hbn : bn < 2) :
    carryTransferLocal 1 bm bn =
      !![(if (bm = 0 ∧ bn = 1) ∨ (bm = 1 ∧ bn = 0) then (1 : Real) else 0),
         (if bm = 0 ∧ bn = 0 then (1 : Real) else 0);
         0,
         (if bm = 1 ∧ bn = 1 then (1 : Real) else 0)] := by
  ext i j
  interval_cases bm <;> interval_cases bn <;> fin_cases i <;> fin_cases j <;>
    simp [carryTransferLocal]

/-- Ordered `L`-site Carry-MPO matrix product `T^{[t_{L-1}]} ⋯ T^{[t_1]} T^{[t_0]}`. -/
def carryMpoChain : Nat → Nat → Nat → Nat → Matrix (Fin 2) (Fin 2) Real
  | 0, _, _, _ => 1
  | L + 1, t, m, n =>
      carryMpoChain L (t / 2) (m / 2) (n / 2) * carryTransferLocal (t % 2) (m % 2) (n % 2)

lemma mod_two_mul_eq (x P : Nat) (hP : 0 < P) :
    x % (2 * P) = (x % 2) + 2 * ((x / 2) % P) := by
  have h1 : x = (x % 2) + 2 * (x / 2) := (Nat.mod_add_div x 2).symm
  have h2 : x / 2 = ((x / 2) % P) + P * ((x / 2) / P) := (Nat.mod_add_div (x / 2) P).symm
  have h3 : x = ((x % 2) + 2 * ((x / 2) % P)) + (2 * P) * ((x / 2) / P) := by
    calc x = (x % 2) + 2 * (x / 2) := h1
      _ = (x % 2) + 2 * (((x / 2) % P) + P * ((x / 2) / P)) := by rw [← h2]
      _ = ((x % 2) + 2 * ((x / 2) % P)) + (2 * P) * ((x / 2) / P) := by ring
  have hlt1 : x % 2 < 2 := Nat.mod_lt x (by decide)
  have hlt2 : (x / 2) % P < P := Nat.mod_lt (x / 2) hP
  calc x % (2 * P)
      = (((x % 2) + 2 * ((x / 2) % P)) + (2 * P) * ((x / 2) / P)) % (2 * P) := by rw [← h3]
    _ = ((x % 2) + 2 * ((x / 2) % P)) % (2 * P) := Nat.add_mul_mod_self_left _ _ _
    _ = (x % 2) + 2 * ((x / 2) % P) := Nat.mod_eq_of_lt (by omega)

/-- Exact `L`-bit full-adder contraction invariant of `carryMpoChain`. -/
theorem carryMpoChain_entry_eq_indicator (L : Nat) :
    ∀ (t m n : Nat) (cOut cIn : Fin 2),
      carryMpoChain L t m n cOut cIn =
        if (m % (2 ^ L)) + (n % (2 ^ L)) + cIn.1 = (t % (2 ^ L)) + (2 ^ L) * cOut.1
        then 1 else 0 := by
  induction L with
  | zero =>
    intro t m n cOut cIn
    fin_cases cOut <;> fin_cases cIn <;> simp [carryMpoChain, Nat.mod_one]
  | succ L ih =>
    intro t m n cOut cIn
    simp only [carryMpoChain, Matrix.mul_apply, Fin.sum_univ_two]
    rw [ih (t / 2) (m / 2) (n / 2) cOut 0, ih (t / 2) (m / 2) (n / 2) cOut 1]
    simp only [carryTransferLocal, Fin.val_zero, Fin.val_one]
    have hpow : 2 ^ (L + 1) = 2 * (2 ^ L) := pow_succ' 2 L
    have hPpos : 0 < 2 ^ L := Nat.two_pow_pos L
    have hm : m % (2 ^ (L + 1)) = (m % 2) + 2 * ((m / 2) % (2 ^ L)) := by
      rw [hpow]; exact mod_two_mul_eq m (2 ^ L) hPpos
    have hn : n % (2 ^ (L + 1)) = (n % 2) + 2 * ((n / 2) % (2 ^ L)) := by
      rw [hpow]; exact mod_two_mul_eq n (2 ^ L) hPpos
    have ht : t % (2 ^ (L + 1)) = (t % 2) + 2 * ((t / 2) % (2 ^ L)) := by
      rw [hpow]; exact mod_two_mul_eq t (2 ^ L) hPpos
    rw [hm, hn, ht, hpow, mul_assoc]
    simp only [Nat.mod_mod]
    set rm := m % 2
    set rn := n % 2
    set rt := t % 2
    set qm := (m / 2) % (2 ^ L)
    set qn := (n / 2) % (2 ^ L)
    set qt := (t / 2) % (2 ^ L)
    set Pc := (2 ^ L) * cOut.1
    have hrm : rm < 2 := Nat.mod_lt m (by decide)
    have hrn : rn < 2 := Nat.mod_lt n (by decide)
    have hrt : rt < 2 := Nat.mod_lt t (by decide)
    have hcIn : cIn.1 < 2 := cIn.2
    split_ifs <;> · (try norm_num); (try omega)

/-- Boundary `(c_L = 0, c_0 = 0)` contraction reproduces `1_{m + n = 2N}` whenever `m + n < 2^L`
    and `2N < 2^L`. -/
theorem carryMpoChain_zero_zero_eq_goldbach_indicator {L twoN m n : Nat}
    (hsum : m + n < 2 ^ L) (ht : twoN < 2 ^ L) :
    carryMpoChain L twoN m n 0 0 = if m + n = twoN then 1 else 0 := by
  rw [carryMpoChain_entry_eq_indicator]
  have hm : m % (2 ^ L) = m := Nat.mod_eq_of_lt (by omega)
  have hn : n % (2 ^ L) = n := Nat.mod_eq_of_lt (by omega)
  have htwoN : twoN % (2 ^ L) = twoN := Nat.mod_eq_of_lt ht
  simp only [hm, hn, htwoN, Fin.val_zero, add_zero, mul_zero]

/-- **Paper 1, Theorem 1.1(2) (Exact Bond-Dimension-2 Spinor Carry-MPO, Eq. (1.9))**:
    For every integer `twoN ≥ 4` and every bit-length `L` with `2 * twoN ≤ 2^L`
    (in particular `L = ⌈log_2(2N)⌉ + 1`), bilinear contraction of the bond-dimension-2
    Carry-MPO over odd summands `< 2N` equals `R_odd(2N)` identically. -/
theorem paper1_thm1_1_bond_dim_two_carry_mpo {twoN L : Nat}
    (heven : twoN % 2 = 0) (hL : 2 * twoN ≤ 2 ^ L) :
    R_odd_goldbach twoN =
      ∑ m ∈ (Finset.Ico 1 twoN).filter (fun m => m % 2 = 1),
        ∑ n ∈ (Finset.Ico 1 twoN).filter (fun n => n % 2 = 1),
          (Λ m) * (Λ n) * carryMpoChain L twoN m n 0 0 := by
  unfold R_odd_goldbach
  have hfilt : (Finset.Ico 1 twoN).filter (fun m => m % 2 = 1 ∧ (twoN - m) % 2 = 1) =
      (Finset.Ico 1 twoN).filter (fun m => m % 2 = 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hm, hm1, _⟩; exact ⟨hm, hm1⟩
    · rintro ⟨hm, hm1⟩; refine ⟨hm, hm1, by omega⟩
  rw [hfilt]
  apply Finset.sum_congr rfl
  intro m hm
  have hm_mem := Finset.mem_filter.mp hm
  have hm_lt : m < twoN := (Finset.mem_Ico.mp hm_mem.1).2
  have hm_ge : 1 ≤ m := (Finset.mem_Ico.mp hm_mem.1).1
  have hm_odd : m % 2 = 1 := hm_mem.2
  let n0 := twoN - m
  have hn0_mem : n0 ∈ (Finset.Ico 1 twoN).filter (fun n => n % 2 = 1) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]
    dsimp [n0]; omega
  rw [Finset.sum_eq_single n0]
  · rw [carryMpoChain_zero_zero_eq_goldbach_indicator (by dsimp [n0]; omega) (by omega)]
    have hsum : m + n0 = twoN := by dsimp [n0]; omega
    rw [if_pos hsum, mul_one]
  · intro n hn hne
    have hn_lt : n < twoN := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
    rw [carryMpoChain_zero_zero_eq_goldbach_indicator (by omega) (by omega)]
    have hneq : m + n ≠ twoN := by dsimp [n0] at hne; omega
    rw [if_neg hneq, mul_zero]
  · intro habs
    exact False.elim (habs hn0_mem)

/-! ### Part 3: Theorem 1.1(3) — Carry Freeze at `2N = 2^k` & Walsh-Hadamard Parity Laws -/

/-- Internal carry freeze at `2N = 2^k`:
    1. At bit `0` (`t_0 = 0`, odd `m, n`), `c_0 = 0` forces `c_1 = 1`;
    2. At every intermediate bit `t_j = 0`, `c = 1` cannot transition to `c = 0`, and its `(1, 1)`
       weight is `1_{(b_m % 2) + (b_n % 2) = 1}`;
    3. At bit `k` (`t_k = 1`, `b_k(m) = b_k(n) = 0`), `c_{k+1} = 0` requires `c_k = 1`. -/
theorem carryMpo_pow_two_internal_carry_freeze (bm bn : Nat) :
    carryTransferLocal 0 1 1 0 0 = 0 ∧
    carryTransferLocal 0 1 1 1 0 = 1 ∧
    carryTransferLocal 0 bm bn 0 1 = 0 ∧
    carryTransferLocal 0 bm bn 1 1 = (if (bm % 2) + (bn % 2) = 1 then 1 else 0) ∧
    carryTransferLocal 1 0 0 0 0 = 0 ∧
    carryTransferLocal 1 0 0 0 1 = 1 := by
  have hbm : bm % 2 < 2 := Nat.mod_lt bm (by decide)
  have hbn : bn % 2 < 2 := Nat.mod_lt bn (by decide)
  refine ⟨by simp [carryTransferLocal], by simp [carryTransferLocal], ?_, ?_,
          by simp [carryTransferLocal], by simp [carryTransferLocal]⟩
  · unfold carryTransferLocal
    interval_cases (bm % 2) <;> interval_cases (bn % 2) <;> simp
  · unfold carryTransferLocal
    interval_cases (bm % 2) <;> interval_cases (bn % 2) <;> simp

/-- `d`-bit boolean hypercube vector `x ∈ {0, 1}^d`. -/
abbrev BVec (d : Nat) : Type := Fin d → Fin 2

/-- Bitwise complement `x ⊕ 1_d` on `{0, 1}^d`. -/
def bvecFlip {d : Nat} (x : BVec d) : BVec d :=
  fun j => ⟨1 - (x j).1, by have := (x j).2; omega⟩

lemma bvecFlip_involutive {d : Nat} (x : BVec d) : bvecFlip (bvecFlip x) = x := by
  ext j
  simp only [bvecFlip]
  have := (x j).2
  omega

/-- Binary value `∑_{j=0}^{d-1} x_j 2^j < 2^d` of `x ∈ {0, 1}^d`. -/
def bvecToNat : {d : Nat} → BVec d → Nat
  | 0, _ => 0
  | _ + 1, x => (x 0).1 + 2 * bvecToNat (fun j => x j.succ)

/-- Inverse decoding from `u : Nat` to `{0, 1}^d`. -/
def natToBVec (d u : Nat) : BVec d :=
  fun j => ⟨bitAt j.1 u, bitAt_lt_two j.1 u⟩

lemma bvecToNat_lt : ∀ {d : Nat} (x : BVec d), bvecToNat x < 2 ^ d
  | 0, _ => by simp [bvecToNat]
  | _ + 1, x => by
    simp only [bvecToNat, pow_succ']
    have h0 := (x 0).2
    have hrec := bvecToNat_lt (fun j => x j.succ)
    omega

lemma bvecToNat_natToBVec : ∀ (d u : Nat), u < 2 ^ d → bvecToNat (natToBVec d u) = u
  | 0, u, hu => by simp [bvecToNat] at *; omega
  | d + 1, u, hu => by
    simp only [bvecToNat, natToBVec, Fin.val_zero, bitAt_zero]
    have htail : (fun j : Fin d => (⟨bitAt (j.succ).1 u, bitAt_lt_two (j.succ).1 u⟩ : Fin 2)) =
        natToBVec d (u / 2) := by
      ext j
      simp only [natToBVec, Fin.val_succ, bitAt_succ]
    rw [htail, bvecToNat_natToBVec d (u / 2) (by rw [pow_succ'] at hu; omega)]
    omega

lemma natToBVec_bvecToNat : ∀ {d : Nat} (x : BVec d), natToBVec d (bvecToNat x) = x
  | 0, x => by ext j; exact Fin.elim0 j
  | d + 1, x => by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp only [natToBVec, Fin.val_zero, bitAt_zero, bvecToNat]
      have h0 := (x 0).2
      omega
    · intro i
      simp only [natToBVec, Fin.val_succ, bitAt_succ, bvecToNat]
      have h0 := (x 0).2
      have hdiv : ((x 0).1 + 2 * bvecToNat (fun l : Fin d => x l.succ)) / 2 =
          bvecToNat (fun l : Fin d => x l.succ) := by omega
      rw [hdiv]
      exact congrArg Fin.val (congrFun (natToBVec_bvecToNat (fun l : Fin d => x l.succ)) i)

lemma bvecToNat_add_flip : ∀ {d : Nat} (x : BVec d),
    bvecToNat x + bvecToNat (bvecFlip x) = 2 ^ d - 1
  | 0, _ => by simp [bvecToNat]
  | d + 1, x => by
    simp only [bvecToNat]
    have h0 : (bvecFlip x 0).1 = 1 - (x 0).1 := rfl
    have htail : (fun j : Fin d => bvecFlip x j.succ) = bvecFlip (fun j : Fin d => x j.succ) := rfl
    rw [h0, htail]
    have hx0 := (x 0).2
    have hih := bvecToNat_add_flip (fun j : Fin d => x j.succ)
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega

/-- Walsh-Hadamard sign `(-1)^{⟨S, x⟩}` for `S ⊆ {0, ..., d - 1}` and `x ∈ {0, 1}^d`. -/
def walshSign {d : Nat} (S : Finset (Fin d)) (x : BVec d) : Real :=
  ∏ j ∈ S, (-1 : Real) ^ (x j).1

/-- Walsh-Hadamard transform `f̂_W(S) = ∑_{x ∈ 𝔽_2^d} f(x) (-1)^{⟨S, x⟩}`. -/
def walshTransform {d : Nat} (f : BVec d → Real) (S : Finset (Fin d)) : Real :=
  ∑ x : BVec d, f x * walshSign S x

lemma walshSign_flip {d : Nat} (S : Finset (Fin d)) (x : BVec d) :
    walshSign S (bvecFlip x) = ((-1 : Real) ^ S.card) * walshSign S x := by
  unfold walshSign bvecFlip
  have hterm : ∀ j ∈ S, (-1 : Real) ^ (1 - (x j).1) = (-1 : Real) * (-1 : Real) ^ (x j).1 := by
    intro j _
    have hj := (x j).2
    interval_cases (x j).1 <;> norm_num
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]

/-- Hypercube Walsh orthogonality: `∑_S (-1)^{⟨S, x⟩ + ⟨S, y⟩} = 2^d * 1_{x = y}`. -/
lemma sum_walshSign_mul_eq {d : Nat} (x y : BVec d) :
    (∑ S : Finset (Fin d), walshSign S x * walshSign S y) =
      if x = y then (2 : Real) ^ d else 0 := by
  unfold walshSign
  have hprod : ∀ S : Finset (Fin d),
      (∏ j ∈ S, (-1 : Real) ^ (x j).1) * (∏ j ∈ S, (-1 : Real) ^ (y j).1) =
        ∏ j ∈ S, ((-1 : Real) ^ (x j).1 * (-1 : Real) ^ (y j).1) :=
    fun S => (Finset.prod_mul_distrib).symm
  simp_rw [hprod]
  have huniv : (Finset.univ : Finset (Finset (Fin d))) = (Finset.univ : Finset (Fin d)).powerset := by
    ext S; simp
  change (∑ S ∈ (Finset.univ : Finset (Finset (Fin d))),
      ∏ j ∈ S, ((-1 : Real) ^ (x j).1 * (-1 : Real) ^ (y j).1)) = _
  rw [huniv, ← Finset.prod_one_add]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    have h2 : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        (1 : Real) + (-1 : Real) ^ (x j).1 * (-1 : Real) ^ (x j).1 = 2 := by
      intro j _
      have hj := (x j).2
      interval_cases (x j).1 <;> norm_num
    rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [if_neg hxy]
    have hdiff : ∃ j : Fin d, x j ≠ y j := by
      by_contra hall
      push_neg at hall
      exact hxy (funext hall)
    rcases hdiff with ⟨j0, hj0⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
    have hx0 := (x j0).2
    have hy0 := (y j0).2
    have hval_ne : (x j0).1 ≠ (y j0).1 := fun h => hj0 (Fin.ext h)
    interval_cases (x j0).1 <;> interval_cases (y j0).1 <;> first | contradiction | norm_num

/-- **Paper 1, Theorem 1.1(3a) (Walsh-Hadamard Identity at `2N = 2^k`, Eq. (1.10))**:
    For every `k ≥ 2` and `f(x) = Λ(2 * val(x) + 1)` on `x ∈ 𝔽_2^{k-1}`,
    `R_odd(2^k) = (1 / 2^(k - 1)) * ∑_{S ⊆ {0, ..., k - 2}} (-1)^|S| * f̂_W(S)^2`. -/
theorem paper1_thm1_1_walsh_goldbach_pow_two {k : Nat} (hk : 2 ≤ k) :
    let d := k - 1
    let f : BVec d → Real := fun x => Λ (2 * bvecToNat x + 1)
    R_odd_goldbach (2 ^ k) =
      ((1 : Real) / ((2 : Real) ^ d)) *
        (∑ S : Finset (Fin d), ((-1 : Real) ^ S.card) * (walshTransform f S) ^ 2) := by
  intro d f
  have hk_eq : k = d + 1 := by omega
  have hsum_S :
      (∑ S : Finset (Fin d), ((-1 : Real) ^ S.card) * (walshTransform f S) ^ 2) =
        ((2 : Real) ^ d) * (∑ x : BVec d, f x * f (bvecFlip x)) := by
    have hexp : ∀ S : Finset (Fin d),
        ((-1 : Real) ^ S.card) * (walshTransform f S) ^ 2 =
          ∑ x : BVec d, ∑ y : BVec d,
            f x * f y * (walshSign S (bvecFlip x) * walshSign S y) := by
      intro S
      unfold walshTransform
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [walshSign_flip]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc (∑ x : BVec d, ∑ S : Finset (Fin d), ∑ y : BVec d,
            f x * f y * (walshSign S (bvecFlip x) * walshSign S y))
        = ∑ x : BVec d, ∑ y : BVec d,
            (f x * f y) * (∑ S : Finset (Fin d), walshSign S (bvecFlip x) * walshSign S y) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          rw [← Finset.mul_sum]
      _ = ∑ x : BVec d, (f x * f (bvecFlip x)) * ((2 : Real) ^ d) := by
          apply Finset.sum_congr rfl
          intro x _
          simp_rw [sum_walshSign_mul_eq]
          rw [Finset.sum_eq_single (bvecFlip x)]
          · rw [if_pos rfl]
          · intro y _ hne
            rw [if_neg (fun h => hne h.symm), mul_zero]
          · intro habs
            exact False.elim (habs (Finset.mem_univ _))
      _ = ((2 : Real) ^ d) * (∑ x : BVec d, f x * f (bvecFlip x)) := by
          rw [← Finset.sum_mul, mul_comm]
  rw [hsum_S]
  have hpow_ne : ((2 : Real) ^ d) ≠ 0 := pow_ne_zero d (by norm_num)
  have hcancel : ((1 : Real) / ((2 : Real) ^ d)) *
      (((2 : Real) ^ d) * (∑ x : BVec d, f x * f (bvecFlip x))) =
      ∑ x : BVec d, f x * f (bvecFlip x) := by
    field_simp [hpow_ne]
  rw [hcancel]
  unfold R_odd_goldbach
  have heven : (2 ^ k) % 2 = 0 := by
    rw [hk_eq, pow_succ']; omega
  have hfilt : (Finset.Ico 1 (2 ^ k)).filter (fun m => m % 2 = 1 ∧ (2 ^ k - m) % 2 = 1) =
      (Finset.Ico 1 (2 ^ k)).filter (fun m => m % 2 = 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hm, hm1, _⟩; exact ⟨hm, hm1⟩
    · rintro ⟨hm, hm1⟩; refine ⟨hm, hm1, by omega⟩
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun (x : BVec d) _ => 2 * bvecToNat x + 1) ?_ ?_ ?_ ?_
  · intro x _
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have hlt := bvecToNat_lt x
    have hpk : 2 ^ k = 2 * 2 ^ d := by rw [hk_eq, pow_succ']
    omega
  · intro x₁ _ x₂ _ heq
    dsimp only at heq
    have hv : bvecToNat x₁ = bvecToNat x₂ := by omega
    calc x₁ = natToBVec d (bvecToNat x₁) := (natToBVec_bvecToNat x₁).symm
      _ = natToBVec d (bvecToNat x₂) := by rw [hv]
      _ = x₂ := natToBVec_bvecToNat x₂
  · intro m hm
    have hm_mem := Finset.mem_filter.mp hm
    have hm_lt : m < 2 ^ k := (Finset.mem_Ico.mp hm_mem.1).2
    have hm_odd : m % 2 = 1 := hm_mem.2
    have hu_lt : m / 2 < 2 ^ d := by
      have hpk : 2 ^ k = 2 * 2 ^ d := by rw [hk_eq, pow_succ']
      omega
    refine ⟨natToBVec d (m / 2), Finset.mem_univ _, ?_⟩
    dsimp only
    rw [bvecToNat_natToBVec d (m / 2) hu_lt]
    omega
  · intro x _
    dsimp only [f]
    congr 2
    have hflip := bvecToNat_add_flip x
    have hlt := bvecToNat_lt x
    have hpk : 2 ^ k = 2 * 2 ^ d := by rw [hk_eq, pow_succ']
    omega

/-- **Paper 1, Theorem 1.1(3b) (Odd-Hamming Walsh Annihilation under Reflection Symmetry)**:
    For any reflection-symmetric sequence `Δ(2^k - n) = Δ(n)` on odd `n ∈ (0, 2^k)`,
    `Δ̃(x) := Δ(2 * val(x) + 1)` has `walshTransform Δ̃ S = 0` for every odd-weight subset `S`. -/
theorem paper1_thm1_1_odd_hamming_walsh_zero {k : Nat} (hk : 2 ≤ k)
    (Delta : Nat → Real)
    (hsym : ∀ n : Nat, n % 2 = 1 → 0 < n → n < 2 ^ k → Delta (2 ^ k - n) = Delta n)
    (S : Finset (Fin (k - 1))) (hodd : S.card % 2 = 1) :
    let DeltaTilde : BVec (k - 1) → Real := fun x => Delta (2 * bvecToNat x + 1)
    walshTransform DeltaTilde S = 0 := by
  intro DeltaTilde
  have hk_eq : k = (k - 1) + 1 := by omega
  have hinv : walshTransform DeltaTilde S =
      ((-1 : Real) ^ S.card) * walshTransform DeltaTilde S := by
    unfold walshTransform
    calc (∑ x : BVec (k - 1), DeltaTilde x * walshSign S x)
        = ∑ x : BVec (k - 1), DeltaTilde (bvecFlip x) * walshSign S (bvecFlip x) := by
          refine Finset.sum_bij (fun x _ => bvecFlip x) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ _ x₂ _ heq
            dsimp only at heq
            calc x₁ = bvecFlip (bvecFlip x₁) := (bvecFlip_involutive x₁).symm
              _ = bvecFlip (bvecFlip x₂) := by rw [heq]
              _ = x₂ := bvecFlip_involutive x₂
          · intro y _
            exact ⟨bvecFlip y, Finset.mem_univ _, bvecFlip_involutive y⟩
          · intro x _
            dsimp only
            rw [bvecFlip_involutive]
      _ = ((-1 : Real) ^ S.card) * (∑ x : BVec (k - 1), DeltaTilde x * walshSign S x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          have hflip := bvecToNat_add_flip x
          have hlt := bvecToNat_lt x
          have hpk : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [hk_eq, pow_succ']
          have hcomp : 2 * bvecToNat (bvecFlip x) + 1 = 2 ^ k - (2 * bvecToNat x + 1) := by
            omega
          have hdelta : DeltaTilde (bvecFlip x) = DeltaTilde x := by
            change Delta (2 * bvecToNat (bvecFlip x) + 1) = Delta (2 * bvecToNat x + 1)
            rw [hcomp, hsym (2 * bvecToNat x + 1) (by omega) (by omega) (by omega)]
          rw [hdelta, walshSign_flip]
          ring
  have hneg1 : (-1 : Real) ^ S.card = -1 := by
    obtain ⟨m, hm⟩ : ∃ m, S.card = 2 * m + 1 := ⟨S.card / 2, by omega⟩
    rw [hm, pow_add, pow_mul]
    norm_num
  rw [hneg1] at hinv
  linarith

end GoldbachZfcReduction
