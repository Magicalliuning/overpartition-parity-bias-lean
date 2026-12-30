module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

public section

namespace OverpartitionParityBias

/-!
# Core combinatorial definitions and 2-adic binomial valuation lemmas (`arXiv:2612.30858`)
-/

/-- Number of missing positive integers strictly less than the largest part of `π`. -/
@[expose] def missingCount {m : ℕ} (π : Nat.Partition m) : ℕ :=
  ((Finset.Ioo 0 (π.parts.toFinset.sup id)).filter (· ∉ π.parts)).card

/-- Single-colour signed overpartition bias `M(m) = M_1(m)`. -/
@[expose] def M1 (m : ℕ) : ℤ :=
  ∑ π : Nat.Partition m, ∑ _ov ∈ π.parts.toFinset.powerset, ((-1 : ℤ) ^ missingCount π)

/-- `k`-colour signed overpartition bias `M_k(N)`. -/
@[expose] def Mk (k N : ℕ) : ℤ :=
  ∑ c ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (N + 1)).filter (fun c => ∑ i, c i = N),
    ∏ i : Fin k, M1 (c i)

/-- Number of ordered representations `N = a_1^2 + ⋯ + a_m^2` with `a_i ∈ ℤ_{≥ 1}`. -/
@[expose] def rCount (m N : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin m => Finset.Icc 1 N).filter (fun a => ∑ i, a i ^ 2 = N)).card

/-- Indicator `δ(N) = 1` iff `N = 2 a^2` for some odd `a ≥ 1`. -/
@[expose] def delta (N : ℕ) : ℤ :=
  if ((Finset.range (N + 1)).filter (fun a => a % 2 = 1 ∧ N = 2 * a ^ 2)).card ≠ 0 then 1 else 0

lemma delta_eq_one_of {N a : ℕ} (ha : Odd a) (hN : N = 2 * a ^ 2) : delta N = 1 := by
  unfold delta
  have hne : ((Finset.range (N + 1)).filter (fun x => x % 2 = 1 ∧ N = 2 * x ^ 2)).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), Nat.odd_iff.mp ha, hN⟩⟩
  rw [ite_eq_left (Finset.card_ne_zero.mpr hne)]

lemma delta_eq_zero_of {N : ℕ} (h : ¬ ∃ a : ℕ, Odd a ∧ N = 2 * a ^ 2) : delta N = 0 := by
  unfold delta
  rw [ite_eq_right]
  intro hne
  obtain ⟨a, ha⟩ := Finset.card_ne_zero.mp hne
  simp only [Finset.mem_filter] at ha
  exact h ⟨a, Nat.odd_iff.mpr ha.2.1, ha.2.2⟩

/-- Sign `ε_k(N) = -1` iff `N` is even and `4 ∤ k`. -/
@[expose] def eps (k N : ℕ) : ℤ :=
  if Even N ∧ ¬ (4 ∣ k) then -1 else 1

lemma M1_eq_sum_two_pow (m : ℕ) :
    M1 m = ∑ π : Nat.Partition m, (2 : ℤ) ^ π.parts.toFinset.card * (-1 : ℤ) ^ missingCount π := by
  unfold M1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
  push_cast
  rfl

lemma M1_zero : M1 0 = 1 := by
  rw [M1_eq_sum_two_pow]
  have huniq : (Finset.univ : Finset (Nat.Partition 0)) = {Nat.Partition.indiscrete 0} := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext
    have h0 : π.parts = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have hpos : 0 < x := π.parts_pos hx
      have hle : x ≤ π.parts.sum := Multiset.le_sum_of_mem hx
      rw [π.parts_sum] at hle
      omega
    rw [h0]
    simp
  rw [huniq, Finset.sum_singleton]
  simp [missingCount]

lemma Mk_one (N : ℕ) : Mk 1 N = M1 N := by
  unfold Mk
  have hset : ((Fintype.piFinset fun _ : Fin 1 => Finset.range (N + 1)).filter
      (fun c => ∑ i, c i = N)) = {fun _ => N} := by
    ext c
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton,
      Fin.sum_univ_one]
    constructor
    · rintro ⟨_, hsum⟩
      ext i
      rw [Fin.eq_zero i]
      exact hsum
    · rintro rfl
      exact ⟨fun _ => Nat.lt_succ_self N, rfl⟩
  rw [hset, Finset.sum_singleton, Fin.prod_univ_one]

/-! ### 2-adic valuation lemmas for binomial coefficients (Lemma 3.2 of `arXiv:2612.30858`) -/

lemma two_pow_padicValNat_dvd {n : ℕ} (_hn : n ≠ 0) :
    2 ^ padicValNat 2 n ∣ n :=
  pow_padicValNat_dvd

lemma dvd_iff_padicValNat_le {n e : ℕ} (hn : n ≠ 0) :
    2 ^ e ∣ n ↔ e ≤ padicValNat 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact padicValNat_dvd_iff_le hn

lemma mul_choose_eq (k m : ℕ) (hm : 1 ≤ m) :
    m * Nat.choose k m = k * Nat.choose (k - 1) (m - 1) := by
  cases m with
  | zero => omega
  | succ m' =>
    cases k with
    | zero => simp
    | succ k' =>
      have h := Nat.add_one_mul_choose_eq k' m'
      simpa [Nat.succ_eq_add_one, mul_comm] using h.symm

/-- **Lemma 3.2 (`arXiv:2612.30858`)**: `2^(α + e - ν_2(m)) ∣ 2^e * C(k, m)` whenever `m ≥ 1`. -/
lemma two_pow_dvd_mul_choose {k m e : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (he : padicValNat 2 m ≤ e) :
    2 ^ (padicValNat 2 k + e - padicValNat 2 m) ∣ 2 ^ e * Nat.choose k m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm0 : m ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hmc : m * Nat.choose k m = k * Nat.choose (k - 1) (m - 1) := mul_choose_eq k m hm
  by_cases hc : Nat.choose k m = 0
  · simp [hc]
  · have hmul0 : m * Nat.choose k m ≠ 0 := mul_ne_zero hm0 hc
    have hv_lhs : padicValNat 2 (m * Nat.choose k m) =
        padicValNat 2 m + padicValNat 2 (Nat.choose k m) :=
      padicValNat.mul hm0 hc
    have hkc_ne : k * Nat.choose (k - 1) (m - 1) ≠ 0 := by rw [← hmc]; exact hmul0
    have hch1_ne : Nat.choose (k - 1) (m - 1) ≠ 0 := right_ne_zero_of_mul hkc_ne
    have hv_rhs : padicValNat 2 (k * Nat.choose (k - 1) (m - 1)) =
        padicValNat 2 k + padicValNat 2 (Nat.choose (k - 1) (m - 1)) :=
      padicValNat.mul hk0 hch1_ne
    have hle : padicValNat 2 k ≤ padicValNat 2 m + padicValNat 2 (Nat.choose k m) := by
      rw [← hv_lhs, hmc, hv_rhs]
      omega
    rw [dvd_iff_padicValNat_le (mul_ne_zero (pow_ne_zero _ (by decide)) hc)]
    rw [padicValNat.mul (pow_ne_zero _ (by decide)) hc, padicValNat.prime_pow]
    omega

lemma padicValNat_two_lt (m : ℕ) (hm : 1 ≤ m) : padicValNat 2 m < m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : 2 ^ padicValNat 2 m ≤ m := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have h2 : padicValNat 2 m < 2 ^ padicValNat 2 m := Nat.lt_two_pow_self
  omega

/-- For `m ≥ 5`, `4 + ν_2(m) ≤ m`. -/
lemma four_add_padicValNat_le {m : ℕ} (hm : 5 ≤ m) :
    4 + padicValNat 2 m ≤ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd : 2 ^ padicValNat 2 m ∣ m := pow_padicValNat_dvd
  set v := padicValNat 2 m
  have hpow : 2 ^ v ≤ m := Nat.le_of_dvd (by omega) hdvd
  match v with
  | 0 => omega
  | 1 =>
    rcases hdvd with ⟨q, hq⟩
    omega
  | 2 =>
    rcases hdvd with ⟨q, hq⟩
    omega
  | 3 =>
    rcases hdvd with ⟨q, hq⟩
    omega
  | v' + 4 =>
    have haux : ∀ t : ℕ, 4 + (t + 4) ≤ 2 ^ (t + 4) := by
      intro t
      induction t with
      | zero => decide
      | succ t ih =>
        rw [pow_succ]
        omega
    have := haux v'
    omega

/-- For `m ≥ 3`, `5 + ν_2(m) ≤ 2 * m`. -/
lemma five_add_padicValNat_le_two_mul {m : ℕ} (hm : 3 ≤ m) :
    5 + padicValNat 2 m ≤ 2 * m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd : 2 ^ padicValNat 2 m ∣ m := pow_padicValNat_dvd
  set v := padicValNat 2 m
  have hpow : 2 ^ v ≤ m := Nat.le_of_dvd (by omega) hdvd
  match v with
  | 0 => omega
  | 1 =>
    rcases hdvd with ⟨q, hq⟩
    omega
  | 2 =>
    rcases hdvd with ⟨q, hq⟩
    omega
  | v' + 3 =>
    have haux : ∀ t : ℕ, 5 + (t + 3) ≤ 2 * 2 ^ (t + 3) := by
      intro t
      induction t with
      | zero => decide
      | succ t ih =>
        rw [pow_succ]
        omega
    have := haux v'
    omega

lemma dvd_two_mul_choose_two {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (padicValNat 2 k + 1) ∣ 4 * Nat.choose k 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv2 : padicValNat 2 2 = 1 := padicValNat.self (by decide)
  have h := two_pow_dvd_mul_choose (k := k) (m := 2) (e := 2) hk (by decide) (by omega)
  simpa [hv2] using h

lemma dvd_eight_mul_choose_three {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (padicValNat 2 k + 3) ∣ 8 * Nat.choose k 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv3 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have h := two_pow_dvd_mul_choose (k := k) (m := 3) (e := 3) hk (by decide) (by omega)
  simpa [hv3] using h

lemma dvd_sixteen_mul_choose_four {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (padicValNat 2 k + 2) ∣ 16 * Nat.choose k 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv4 : padicValNat 2 4 = 2 := by
    change padicValNat 2 (2 ^ 2) = 2
    exact padicValNat.prime_pow 2
  have h := two_pow_dvd_mul_choose (k := k) (m := 4) (e := 4) hk (by decide) (by omega)
  simpa [hv4] using h

lemma dvd_sixteen_mul_choose_two {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (padicValNat 2 k + 3) ∣ 16 * Nat.choose k 2 := by
  have h := dvd_two_mul_choose_two hk
  have h4 : 2 ^ 2 * 2 ^ (padicValNat 2 k + 1) ∣ 4 * (4 * Nat.choose k 2) :=
    Nat.mul_dvd_mul (by decide) h
  have hpow : 2 ^ 2 * 2 ^ (padicValNat 2 k + 1) = 2 ^ (padicValNat 2 k + 3) := by
    rw [← pow_add]; ring_nf
  rw [hpow, ← mul_assoc] at h4
  exact h4

lemma dvd_two_pow_mul_choose_ge_five {k m : ℕ} (hk : 1 ≤ k) (hm : 5 ≤ m) :
    2 ^ (padicValNat 2 k + 4) ∣ 2 ^ m * Nat.choose k m := by
  have h4 := four_add_padicValNat_le hm
  have h := two_pow_dvd_mul_choose (k := k) (m := m) (e := m) hk (by omega) (by omega)
  have hpow : 2 ^ (padicValNat 2 k + 4) ∣ 2 ^ (padicValNat 2 k + m - padicValNat 2 m) :=
    Nat.pow_dvd_pow 2 (by omega)
  exact dvd_trans hpow h

lemma dvd_four_pow_mul_choose_ge_three {k m : ℕ} (hk : 1 ≤ k) (hm : 3 ≤ m) :
    2 ^ (padicValNat 2 k + 5) ∣ 4 ^ m * Nat.choose k m := by
  have h5 := five_add_padicValNat_le_two_mul hm
  have h := two_pow_dvd_mul_choose (k := k) (m := m) (e := 2 * m) hk (by omega) (by omega)
  have h4eq : (4 : ℕ) ^ m = 2 ^ (2 * m) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  rw [h4eq]
  have hpow : 2 ^ (padicValNat 2 k + 5) ∣ 2 ^ (padicValNat 2 k + 2 * m - padicValNat 2 m) :=
    Nat.pow_dvd_pow 2 (by omega)
  exact dvd_trans hpow h

/-- Write `k = 2^α * u` with `u` odd. -/
lemma eq_two_pow_mul_odd {k : ℕ} (hk : 1 ≤ k) :
    ∃ u : ℕ, Odd u ∧ k = 2 ^ padicValNat 2 k * u := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, hu⟩ := two_pow_padicValNat_dvd (by omega : k ≠ 0)
  refine ⟨u, ?_, hu⟩
  rw [Nat.odd_iff]
  by_contra h
  have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨v, rfl⟩ := h2u
  have hdvd : 2 ^ (padicValNat 2 k + 1) ∣ k := by
    refine ⟨v, ?_⟩
    calc k = 2 ^ padicValNat 2 k * (2 * v) := hu
      _ = 2 ^ (padicValNat 2 k + 1) * v := by rw [pow_succ]; ring
  have hle := (dvd_iff_padicValNat_le (by omega : k ≠ 0)).mp hdvd
  omega

/-- Exact 2-adic valuation of `8 * C(k, 3)` when `α ≥ 2`: `8 * C(k, 3) = 2^(α+3) * v` with `v` odd. -/
lemma eight_mul_choose_three_eq_odd {k : ℕ} (hk : 1 ≤ k) (hα : 2 ≤ padicValNat 2 k) :
    ∃ v : ℕ, Odd v ∧ 8 * Nat.choose k 3 = 2 ^ (padicValNat 2 k + 3) * v := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, ⟨u', hu'⟩, hku⟩ := eq_two_pow_mul_odd hk
  have h4k : 4 ∣ k := by
    have : 2 ^ 2 ∣ 2 ^ padicValNat 2 k := Nat.pow_dvd_pow 2 hα
    exact dvd_trans this ⟨u, hku⟩
  have hk4 : 4 ≤ k := Nat.le_of_dvd (by omega) h4k
  -- 6 * C(k, 3) = k * (k - 1) * (k - 2)
  have h6 : 6 * Nat.choose k 3 = k * (k - 1) * (k - 2) := by
    have h1 := mul_choose_eq k 3 (by decide)
    have h2 := mul_choose_eq (k - 1) 2 (by decide)
    have h3 : Nat.choose (k - 2) 1 = k - 2 := by simp
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub, h3] at h2
    calc 6 * Nat.choose k 3 = 2 * (3 * Nat.choose k 3) := by ring
      _ = 2 * (k * Nat.choose (k - 1) 2) := by rw [h1]
      _ = k * (2 * Nat.choose (k - 1) 2) := by ring
      _ = k * ((k - 1) * (k - 2)) := by rw [h2]
      _ = k * (k - 1) * (k - 2) := by ring
  obtain ⟨v, hv⟩ := dvd_eight_mul_choose_three hk
  refine ⟨v, ?_, hv⟩
  -- Multiply hv by 3: 4 * (6 * C(k,3)) = 3 * 2^(α+3) * v
  -- Meanwhile 4 * k * (k-1) * (k-2) = 2^(α+3) * u * (k-1) * ((k-2)/2), where all 3 factors are odd!
  obtain ⟨m, hm⟩ : ∃ m, k - 2 = 2 * m ∧ Odd m := by
    obtain ⟨q, hq⟩ := h4k
    refine ⟨2 * q - 1, ?_, ?_⟩
    · omega
    · refine ⟨q - 1, ?_⟩; omega
  have hmul : 3 * (2 ^ (padicValNat 2 k + 3) * v) =
      2 ^ (padicValNat 2 k + 3) * (u * (k - 1) * m) := by
    calc 3 * (2 ^ (padicValNat 2 k + 3) * v)
        = 3 * (8 * Nat.choose k 3) := by rw [← hv]
      _ = 4 * (6 * Nat.choose k 3) := by ring
      _ = 4 * (k * (k - 1) * (k - 2)) := by rw [h6]
      _ = 4 * ((2 ^ padicValNat 2 k * u) * (k - 1) * (2 * m)) := by rw [← hku, hm.1]
      _ = 2 ^ (padicValNat 2 k + 3) * (u * (k - 1) * m) := by
          rw [pow_add]; ring
  have h3v : 3 * v = u * (k - 1) * m := by
    have hpos : 0 < 2 ^ (padicValNat 2 k + 3) := pow_pos (by decide) _
    have h3v' : 2 ^ (padicValNat 2 k + 3) * (3 * v) =
        2 ^ (padicValNat 2 k + 3) * (u * (k - 1) * m) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hpos h3v'
  have hodd_u : Odd u := ⟨u', hu'⟩
  have hodd_k1 : Odd (k - 1) := by
    obtain ⟨q, hq⟩ := h4k
    refine ⟨2 * q - 1, ?_⟩; omega
  have hodd_rhs : Odd (u * (k - 1) * m) := (hodd_u.mul hodd_k1).mul hm.2
  rw [← h3v] at hodd_rhs
  rcases hodd_rhs with ⟨t, ht⟩
  rw [Nat.odd_iff]
  omega

/-- Exact 2-adic valuation of `16 * C(k, 4)` when `α ≥ 2`: `16 * C(k, 4) = 2^(α+2) * w` with `w` odd. -/
lemma sixteen_mul_choose_four_eq_odd {k : ℕ} (hk : 1 ≤ k) (hα : 2 ≤ padicValNat 2 k) :
    ∃ w : ℕ, Odd w ∧ 16 * Nat.choose k 4 = 2 ^ (padicValNat 2 k + 2) * w := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, hodd_u, hku⟩ := eq_two_pow_mul_odd hk
  have h4k : 4 ∣ k := dvd_trans (Nat.pow_dvd_pow 2 hα) ⟨u, hku⟩
  have hk4 : 4 ≤ k := Nat.le_of_dvd (by omega) h4k
  have h24 : 24 * Nat.choose k 4 = k * (k - 1) * (k - 2) * (k - 3) := by
    have h1 := mul_choose_eq k 4 (by decide)
    have h2 := mul_choose_eq (k - 1) 3 (by decide)
    have h3 := mul_choose_eq (k - 2) 2 (by decide)
    have h4 : Nat.choose (k - 3) 1 = k - 3 := by simp
    have hs1 : k - 1 - 1 = k - 2 := by omega
    have hs2 : k - 2 - 1 = k - 3 := by omega
    rw [hs2, h4] at h3
    rw [hs1] at h2
    calc 24 * Nat.choose k 4 = 6 * (4 * Nat.choose k 4) := by ring
      _ = 6 * (k * Nat.choose (k - 1) 3) := by rw [h1]
      _ = 2 * k * (3 * Nat.choose (k - 1) 3) := by ring
      _ = 2 * k * ((k - 1) * Nat.choose (k - 2) 2) := by rw [h2]
      _ = k * (k - 1) * (2 * Nat.choose (k - 2) 2) := by ring
      _ = k * (k - 1) * ((k - 2) * (k - 3)) := by rw [h3]
      _ = k * (k - 1) * (k - 2) * (k - 3) := by ring
  obtain ⟨w, hw⟩ := dvd_sixteen_mul_choose_four hk
  refine ⟨w, ?_, hw⟩
  obtain ⟨m, hm1, hm2⟩ : ∃ m, k - 2 = 2 * m ∧ Odd m := by
    obtain ⟨q, hq⟩ := h4k
    refine ⟨2 * q - 1, ?_, ⟨q - 1, ?_⟩⟩ <;> omega
  have hmul : 3 * (2 ^ (padicValNat 2 k + 2) * w) =
      2 ^ (padicValNat 2 k + 2) * (u * (k - 1) * m * (k - 3)) := by
    calc 3 * (2 ^ (padicValNat 2 k + 2) * w)
        = 3 * (16 * Nat.choose k 4) := by rw [← hw]
      _ = 2 * (24 * Nat.choose k 4) := by ring
      _ = 2 * (k * (k - 1) * (k - 2) * (k - 3)) := by rw [h24]
      _ = 2 * ((2 ^ padicValNat 2 k * u) * (k - 1) * (2 * m) * (k - 3)) := by rw [← hku, hm1]
      _ = 2 ^ (padicValNat 2 k + 2) * (u * (k - 1) * m * (k - 3)) := by
          rw [pow_add]; ring
  have h3w : 3 * w = u * (k - 1) * m * (k - 3) := by
    have hpos : 0 < 2 ^ (padicValNat 2 k + 2) := pow_pos (by decide) _
    have h3w' : 2 ^ (padicValNat 2 k + 2) * (3 * w) =
        2 ^ (padicValNat 2 k + 2) * (u * (k - 1) * m * (k - 3)) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hpos h3w'
  have hodd_k1 : Odd (k - 1) := by obtain ⟨q, hq⟩ := h4k; exact ⟨2 * q - 1, by omega⟩
  have hodd_k3 : Odd (k - 3) := by obtain ⟨q, hq⟩ := h4k; exact ⟨2 * q - 2, by omega⟩
  have hodd_rhs : Odd (u * (k - 1) * m * (k - 3)) := ((hodd_u.mul hodd_k1).mul hm2).mul hodd_k3
  rw [← h3w] at hodd_rhs
  rcases hodd_rhs with ⟨t, ht⟩
  rw [Nat.odd_iff]
  omega

/-- When `α ≤ 1` (i.e. `¬ 4 ∣ k`), `2^(α+3) ∣ 16 * C(k, 4)`. -/
lemma dvd_sixteen_mul_choose_four_of_le_one {k : ℕ} (_hk : 1 ≤ k) (hα : padicValNat 2 k ≤ 1) :
    2 ^ (padicValNat 2 k + 3) ∣ 16 * Nat.choose k 4 := by
  have hpow : 2 ^ (padicValNat 2 k + 3) ∣ 16 := by
    have hle : padicValNat 2 k + 3 ≤ 4 := by omega
    exact Nat.pow_dvd_pow 2 hle
  exact dvd_mul_of_dvd_left hpow _

end OverpartitionParityBias
