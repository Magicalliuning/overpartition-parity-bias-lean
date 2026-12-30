module

public import OverpartitionParityBias.Defs
public import OverpartitionParityBias.SumOfSquares
public import OverpartitionParityBias.GenFun
import Mathlib.Tactic

public section

namespace OverpartitionParityBias

/-!
# Proofs of all eight main theorems of `arXiv:2612.30858`

Proves Theorems 1.1 through 1.8 (`thm_main1`, `thm_main2`, `thm_main3`, `thm_c1`, `thm_c2`,
`thm_c3`, `thm_square`, `thm_orbits`) from the master congruences and sum-of-squares lemmas.
-/

private lemma two_mul_choose_two_eq (k : ℕ) (hk : 1 ≤ k) :
    (4 : ℤ) * (Nat.choose k 2 : ℤ) = 2 * (k : ℤ) * ((k : ℤ) - 1) := by
  have h := mul_choose_eq k 2 (by decide)
  have h1 : Nat.choose (k - 1) 1 = k - 1 := by simp
  rw [h1] at h
  have hz : (2 : ℤ) * (Nat.choose k 2 : ℤ) = (k : ℤ) * ((k - 1 : ℕ) : ℤ) := by exact_mod_cast h
  rw [Nat.cast_sub hk, Nat.cast_one] at hz
  linarith

private lemma divisors_two_pow_mul {m e : ℕ} (hm : Odd m) :
    (2 ^ e * m).divisors.card = (e + 1) * m.divisors.card := by
  have hcop : Nat.Coprime (2 ^ e) m := Nat.Coprime.pow_left e (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => by rcases h with ⟨q, hq⟩; rcases hm with ⟨t, ht⟩; omega))
  rw [hcop.card_divisors_mul]
  have h2e : (2 ^ e).divisors.card = e + 1 := by
    rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]
  rw [h2e]

private lemma modEq_of_dvd_pow {a b : ℤ} {e1 e2 : ℕ} (hle : e1 ≤ e2)
    (h : a ≡ b [ZMOD (2 ^ e2 : ℤ)]) : a ≡ b [ZMOD (2 ^ e1 : ℤ)] :=
  h.of_dvd (pow_dvd_pow 2 hle)

/-! ### Theorem 1.1 (`thm_main1`) -/

theorem thm_main1_proof (k : ℕ) (hk : 1 ≤ k) :
    let α := padicValNat 2 k
    (∀ N : ℕ, 1 ≤ N → Mk k N ≡ 0 [ZMOD (2 ^ (α + 1) : ℤ)]) ∧
    (∀ n : ℕ, Mk k (8 * n + 5) ≡ 0 [ZMOD (2 ^ (α + 2) : ℤ)]) ∧
    (∀ n : ℕ, Mk k (4 * n + 3) ≡ 0 [ZMOD (2 ^ (α + 3) : ℤ)]) ∧
    (∀ n : ℕ, Mk k (8 * n + 6) ≡ 0 [ZMOD (2 ^ (α + 3) : ℤ)]) := by
  intro α
  have hk_dvd : (2 : ℤ) ^ α ∣ (k : ℤ) := by
    exact_mod_cast two_pow_padicValNat_dvd (by omega : k ≠ 0)
  have hc2 : (2 : ℤ) ^ (α + 1) ∣ 4 * (Nat.choose k 2 : ℤ) := by
    exact_mod_cast dvd_two_mul_choose_two hk
  have hc4 : (2 : ℤ) ^ (α + 2) ∣ 16 * (Nat.choose k 4 : ℤ) := by
    exact_mod_cast dvd_sixteen_mul_choose_four hk
  have h2k : (2 : ℤ) ^ (α + 1) ∣ 2 * (k : ℤ) := by
    rcases hk_dvd with ⟨q, hq⟩; exact ⟨q, by rw [hq, pow_succ]; ring⟩
  have h4k : (2 : ℤ) ^ (α + 2) ∣ 4 * (k : ℤ) := by
    rcases hk_dvd with ⟨q, hq⟩; exact ⟨q, by rw [hq, pow_add]; ring⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (2): Mk k N ≡ 0 [ZMOD 2^(α+1)]
    intro N hN
    have hm := modEq_of_dvd_pow (show α + 1 ≤ α + 3 by omega) (master_congruence_a hk hN)
    refine hm.trans ?_
    rw [Int.modEq_zero_iff_dvd]
    have h4k1 : (2 : ℤ) ^ (α + 1) ∣ 4 * (k : ℤ) := dvd_trans (pow_dvd_pow 2 (by omega)) h4k
    have hc41 : (2 : ℤ) ^ (α + 1) ∣ 16 * (Nat.choose k 4 : ℤ) := dvd_trans (pow_dvd_pow 2 (by omega)) hc4
    apply dvd_add
    · apply dvd_mul_of_dvd_right
      apply dvd_add (dvd_add (dvd_mul_of_dvd_left h2k _) (dvd_mul_of_dvd_left hc2 _))
        (dvd_mul_of_dvd_left hc41 _)
    · exact dvd_mul_of_dvd_left h4k1 _
  · -- (3): Mk k (8n+5) ≡ 0 [ZMOD 2^(α+2)]
    intro n
    set N := 8 * n + 5
    have hN : 1 ≤ N := by omega
    have hm := modEq_of_dvd_pow (show α + 2 ≤ α + 3 by omega) (master_congruence_a hk hN)
    have hr1 : rCount 1 N = 0 := by
      rw [rCount_one_eq_ite hN, ite_eq_right (not_square_of_mod_eight_eq_five (by omega))]
    have hr2 : Even (rCount 2 N) := even_rCount_two_of_odd ⟨4 * n + 2, by omega⟩
    rw [hr1, Nat.cast_zero, mul_zero, zero_add] at hm
    refine hm.trans ?_
    rw [Int.modEq_zero_iff_dvd]
    rcases hr2 with ⟨t, ht⟩
    have hc2_r2 : (2 : ℤ) ^ (α + 2) ∣ 4 * (Nat.choose k 2 : ℤ) * (rCount 2 N : ℤ) := by
      rcases hc2 with ⟨q, hq⟩
      refine ⟨q * (t : ℤ), ?_⟩
      rw [hq, ht, pow_succ]; push_cast; ring
    exact dvd_add (dvd_mul_of_dvd_right (dvd_add hc2_r2 (dvd_mul_of_dvd_left hc4 _)) _)
      (dvd_mul_of_dvd_left h4k _)
  · -- (4): Mk k (4n+3) ≡ 0 [ZMOD 2^(α+3)]
    intro n
    set N := 4 * n + 3
    have hN : 1 ≤ N := by omega
    have hm := master_congruence_a hk hN
    have hnsq : ¬ ∃ a : ℕ, N = a ^ 2 := not_square_of_mod_four_eq_three (by omega)
    have hr1 : rCount 1 N = 0 := by rw [rCount_one_eq_ite hN, ite_eq_right hnsq]
    have hr2 : rCount 2 N = 0 := rCount_two_eq_zero_of_mod_four_eq_three (by omega)
    have hr4 : 4 ∣ rCount 4 N := four_dvd_rCount_four_of_r1_r2_zero hN hr1 hr2
    have hdev : Even N.divisors.card := even_card_divisors_of_not_square hN hnsq
    rw [hr1, hr2] at hm
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_add] at hm
    refine hm.trans ?_
    rw [Int.modEq_zero_iff_dvd]
    rcases hr4 with ⟨t4, ht4⟩
    rcases hdev with ⟨td, htd⟩
    have hterm4 : (2 : ℤ) ^ (α + 3) ∣ 16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ) := by
      rcases hc4 with ⟨q, hq⟩
      refine ⟨2 * q * (t4 : ℤ), ?_⟩
      rw [hq, ht4, pow_succ]; push_cast; ring
    have htermd : (2 : ℤ) ^ (α + 3) ∣ 4 * (k : ℤ) * (N.divisors.card : ℤ) := by
      rcases h4k with ⟨q, hq⟩
      refine ⟨q * (td : ℤ), ?_⟩
      rw [hq, htd, pow_succ]; push_cast; ring
    exact dvd_add (dvd_mul_of_dvd_right hterm4 _) htermd
  · -- (5): Mk k (8n+6) ≡ 0 [ZMOD 2^(α+3)]
    intro n
    set N := 8 * n + 6
    have hN : 1 ≤ N := by omega
    have hm := master_congruence_a hk hN
    have hnsq : ¬ ∃ a : ℕ, N = a ^ 2 := not_square_of_mod_four_eq_two (by omega)
    have hr1 : rCount 1 N = 0 := by rw [rCount_one_eq_ite hN, ite_eq_right hnsq]
    have hr2 : rCount 2 N = 0 := rCount_two_eq_zero_of_mod_eight_eq_six (by omega)
    have hr4 : 4 ∣ rCount 4 N := four_dvd_rCount_four_of_r1_r2_zero hN hr1 hr2
    have hdev : Even N.divisors.card := even_card_divisors_of_not_square hN hnsq
    rw [hr1, hr2] at hm
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_add] at hm
    refine hm.trans ?_
    rw [Int.modEq_zero_iff_dvd]
    rcases hr4 with ⟨t4, ht4⟩
    rcases hdev with ⟨td, htd⟩
    have hterm4 : (2 : ℤ) ^ (α + 3) ∣ 16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ) := by
      rcases hc4 with ⟨q, hq⟩
      refine ⟨2 * q * (t4 : ℤ), ?_⟩
      rw [hq, ht4, pow_succ]; push_cast; ring
    have htermd : (2 : ℤ) ^ (α + 3) ∣ 4 * (k : ℤ) * (N.divisors.card : ℤ) := by
      rcases h4k with ⟨q, hq⟩
      refine ⟨q * (td : ℤ), ?_⟩
      rw [hq, htd, pow_succ]; push_cast; ring
    exact dvd_add (dvd_mul_of_dvd_right hterm4 _) htermd

/-! ### Theorem 1.2 (`thm_main2`) -/

theorem thm_main2_proof (k : ℕ) (hk : 1 ≤ k) :
    let α := padicValNat 2 k
    (∀ N : ℕ, N % 4 = 2 →
      Mk k N ≡ 2 * (k : ℤ) * ((k : ℤ) - 1) * (rCount 2 N : ℤ) [ZMOD (2 ^ (α + 3) : ℤ)]) ∧
    (1 ≤ α → ∀ N : ℕ, N % 4 = 2 →
      ((∃ a : ℕ, Odd a ∧ N = 2 * a ^ 2) → Mk k N ≡ (2 ^ (α + 1) : ℤ) [ZMOD (2 ^ (α + 2) : ℤ)]) ∧
      ((¬ ∃ a : ℕ, Odd a ∧ N = 2 * a ^ 2) → Mk k N ≡ 0 [ZMOD (2 ^ (α + 2) : ℤ)])) ∧
    (∀ n : ℕ, Mk k (16 * n + 10) ≡ 0 [ZMOD (2 ^ (α + 2) : ℤ)]) := by
  intro α
  have hpart1 : ∀ N : ℕ, N % 4 = 2 →
      Mk k N ≡ 2 * (k : ℤ) * ((k : ℤ) - 1) * (rCount 2 N : ℤ) [ZMOD (2 ^ (α + 3) : ℤ)] := by
    intro N hN4
    have hN : 1 ≤ N := by omega
    have hm := master_congruence_a hk hN
    have hnsq : ¬ ∃ a : ℕ, N = a ^ 2 := not_square_of_mod_four_eq_two hN4
    have hr1 : rCount 1 N = 0 := by rw [rCount_one_eq_ite hN, ite_eq_right hnsq]
    have hr4 : Even (rCount 4 N) := even_rCount_four_of_mod_four_eq_two hN4
    have hdev : Even N.divisors.card := even_card_divisors_of_not_square hN hnsq
    have hsign : (-1 : ℤ) ^ N = 1 := Even.neg_one_pow ⟨N / 2, by omega⟩
    rw [hr1, hsign, one_mul, Nat.cast_zero, mul_zero, zero_add, two_mul_choose_two_eq k hk] at hm
    refine hm.trans ?_
    rw [Int.modEq_iff_dvd]
    have hc4 : (2 : ℤ) ^ (α + 2) ∣ 16 * (Nat.choose k 4 : ℤ) := by
      exact_mod_cast dvd_sixteen_mul_choose_four hk
    have hk_dvd : (2 : ℤ) ^ α ∣ (k : ℤ) := by
      exact_mod_cast two_pow_padicValNat_dvd (by omega : k ≠ 0)
    rcases hc4 with ⟨q4, hq4⟩
    rcases hr4 with ⟨t4, ht4⟩
    rcases hk_dvd with ⟨qk, hqk⟩
    rcases hdev with ⟨td, htd⟩
    refine ⟨-(q4 * (t4 : ℤ) + qk * (td : ℤ)), ?_⟩
    rw [hq4, ht4, hqk, htd]
    have hpow : (2 : ℤ) ^ (α + 3) = (2 : ℤ) ^ (α + 2) * 2 := by rw [pow_succ]
    have hpow' : (2 : ℤ) ^ (α + 2) = (2 : ℤ) ^ α * 4 := by rw [pow_add]; ring
    push_cast
    rw [hpow, hpow']
    ring
  have hpart2 : 1 ≤ α → ∀ N : ℕ, N % 4 = 2 →
      Mk k N ≡ (2 ^ (α + 1) : ℤ) * delta N [ZMOD (2 ^ (α + 2) : ℤ)] := by
    intro hα N hN4
    have h1 := modEq_of_dvd_pow (show α + 2 ≤ α + 3 by omega) (hpart1 N hN4)
    refine h1.trans ?_
    obtain ⟨u, hu_odd, hku⟩ := eq_two_pow_mul_odd hk
    have hk_even : Even k := by
      have : 2 ∣ k := dvd_trans (Nat.pow_dvd_pow 2 hα) (two_pow_padicValNat_dvd (by omega))
      exact even_iff_two_dvd.mpr this
    have hk1_odd : Odd (k - 1) := by rcases hk_even with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
    have hprod_odd : Odd (u * (k - 1)) := hu_odd.mul hk1_odd
    have hr2 := rCount_two_mod_two_of_mod_four_eq_two hN4
    have hcoeff : 2 * (k : ℤ) * ((k : ℤ) - 1) = (2 ^ (α + 1) : ℤ) * ((u * (k - 1) : ℕ) : ℤ) := by
      have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
      rw [Nat.cast_mul, this, hku, pow_succ]
      push_cast; ring
    rw [hcoeff, mul_assoc]
    rw [Int.modEq_iff_dvd] at hr2 ⊢
    rcases hr2 with ⟨t, ht⟩
    rcases hprod_odd with ⟨s, hs⟩
    -- (2^(α+1) * delta - 2^(α+1) * (2s+1) * r2) = 2^(α+1) * ((delta - r2) - 2*s*r2) = 2^(α+2) * (t - s*r2)
    refine ⟨t - (s : ℤ) * (rCount 2 N : ℤ), ?_⟩
    rw [pow_succ, hs]
    push_cast
    linear_combination (2 : ℤ) ^ (α + 1) * ht
  refine ⟨hpart1, ?_, ?_⟩
  · intro hα N hN4
    have hd := hpart2 hα N hN4
    constructor
    · rintro ⟨a, ha_odd, rfl⟩
      rw [delta_eq_one_of ha_odd rfl, mul_one] at hd
      exact hd
    · intro hnot
      rw [delta_eq_zero_of hnot, mul_zero] at hd
      exact hd
  intro n
  set N := 16 * n + 10
  have hN4 : N % 4 = 2 := by omega
  by_cases hα : 1 ≤ α
  · have h2 := hpart2 hα N hN4
    have hd0 : delta N = 0 := by
      apply delta_eq_zero_of
      rintro ⟨a, ⟨t, rfl⟩, ha⟩
      have hmod16 : (2 * (2 * t + 1) ^ 2) % 16 = 2 := by
        have : 2 * (2 * t + 1) ^ 2 = 8 * (t * (t + 1)) + 2 := by ring
        have hev : 2 ∣ t * (t + 1) := by
          rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (m + m + 1), by ring⟩
          · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
        rcases hev with ⟨m, hm⟩
        omega
      omega
    rw [hd0, mul_zero] at h2
    exact h2
  · have hα0 : α = 0 := by omega
    have hk_odd : Odd k := by
      rw [Nat.odd_iff]
      by_contra h
      have h2k : 2 ^ 1 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
      have := (dvd_iff_padicValNat_le (by omega : k ≠ 0)).mp h2k
      omega
    have h1 := modEq_of_dvd_pow (show α + 2 ≤ α + 3 by omega) (hpart1 N hN4)
    refine h1.trans ?_
    rw [Int.modEq_zero_iff_dvd, hα0]
    rcases hk_odd with ⟨t, rfl⟩
    refine ⟨((2 * t + 1 : ℕ) : ℤ) * (t : ℤ) * (rCount 2 N : ℤ), ?_⟩
    push_cast; ring

/-! ### Theorem 1.3 (`thm_main3`) -/

theorem thm_main3_proof (k : ℕ) (hk : 1 ≤ k) :
    let α := padicValNat 2 k
    (1 ≤ α → ∀ n : ℕ, Mk k (16 * n + 14) ≡ 0 [ZMOD (2 ^ (α + 4) : ℤ)]) ∧
    (2 ≤ α → ∀ n : ℕ, Mk k (8 * n + 3) ≡ 0 [ZMOD (2 ^ (α + 4) : ℤ)]) := by
  intro α
  have hc2_16 : (2 : ℤ) ^ (α + 3) ∣ 16 * (Nat.choose k 2 : ℤ) := by
    exact_mod_cast dvd_sixteen_mul_choose_two hk
  have hc3_8 : (2 : ℤ) ^ (α + 3) ∣ 8 * (Nat.choose k 3 : ℤ) := by
    exact_mod_cast dvd_eight_mul_choose_three hk
  have hc4_16 : (2 : ℤ) ^ (α + 2) ∣ 16 * (Nat.choose k 4 : ℤ) := by
    exact_mod_cast dvd_sixteen_mul_choose_four hk
  have hk_dvd : (2 : ℤ) ^ α ∣ (k : ℤ) := by
    exact_mod_cast two_pow_padicValNat_dvd (by omega : k ≠ 0)
  constructor
  · -- (8): α ≥ 1, N = 16n + 14
    intro hα n
    set N := 16 * n + 14
    set m := 8 * n + 7
    have hN : 1 ≤ N := by omega
    have hm_eq : N = 2 ^ 1 * m := by omega
    have hm_odd : Odd m := ⟨4 * n + 3, by omega⟩
    have hm_nsq : ¬ ∃ a : ℕ, m = a ^ 2 := not_square_of_mod_four_eq_three (by omega)
    have hdm_even : Even m.divisors.card := even_card_divisors_of_not_square (by omega) hm_nsq
    have hdN : N.divisors.card = 2 * m.divisors.card := by
      rw [hm_eq, divisors_two_pow_mul hm_odd]
    have hN_nsq : ¬ ∃ a : ℕ, N = a ^ 2 := not_square_of_mod_four_eq_two (by omega)
    have hr1 : rCount 1 N = 0 := by rw [rCount_one_eq_ite hN, ite_eq_right hN_nsq]
    have hr2 : rCount 2 N = 0 := rCount_two_eq_zero_of_mod_eight_eq_six (by omega)
    have hr4 : 4 ∣ rCount 4 N := four_dvd_rCount_four_of_r1_r2_zero hN hr1 hr2
    have hr3_even : Even (rCount 3 N) := by
      rw [Nat.even_iff, rCount_three_mod_two_of_mod_eight_eq_six (by omega)]
      have hdiv : N / 2 = m := by omega
      rw [hdiv, rCount_three_eq_zero_of_mod_eight_eq_seven (by omega)]
    have hmb := master_congruence_b hk hα hN
    have h2N : 2 ∣ N := ⟨m, by omega⟩
    have hN2 : N / 2 = m := by omega
    rw [hr1, hr2, ite_eq_left h2N, hN2] at hmb
    simp only [Nat.cast_zero, mul_zero, zero_add] at hmb
    refine hmb.trans ?_
    rw [Int.modEq_zero_iff_dvd]
    rcases hc3_8 with ⟨q3, hq3⟩
    rcases hr3_even with ⟨t3, ht3⟩
    rcases hc4_16 with ⟨q4, hq4⟩
    rcases hr4 with ⟨t4, ht4⟩
    rcases hk_dvd with ⟨qk, hqk⟩
    rcases hdm_even with ⟨td, htd⟩
    rcases hc2_16 with ⟨q2, hq2⟩
    have ht_3 : (2 : ℤ) ^ (α + 4) ∣ 8 * (Nat.choose k 3 : ℤ) * (rCount 3 N : ℤ) := by
      refine ⟨q3 * (t3 : ℤ), ?_⟩; rw [hq3, ht3, pow_succ]; push_cast; ring
    have ht_4 : (2 : ℤ) ^ (α + 4) ∣ 16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ) := by
      refine ⟨q4 * (t4 : ℤ), ?_⟩
      rw [hq4, ht4, show α + 4 = (α + 2) + 2 by omega, pow_add]; push_cast; ring
    have ht_d : (2 : ℤ) ^ (α + 4) ∣ 4 * (k : ℤ) * (N.divisors.card : ℤ) := by
      refine ⟨qk * (td : ℤ), ?_⟩
      rw [hqk, hdN, htd, pow_add]; push_cast; ring
    have ht_d2 : (2 : ℤ) ^ (α + 4) ∣ 16 * (Nat.choose k 2 : ℤ) * (m.divisors.card : ℤ) := by
      refine ⟨q2 * (td : ℤ), ?_⟩
      rw [hq2, htd, pow_succ]; push_cast; ring
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_add ht_3 ht_4) _) ht_d) ht_d2
  · -- (9): α ≥ 2, N = 8n + 3
    intro hα n
    set N := 8 * n + 3
    have hN : 1 ≤ N := by omega
    have hmb := master_congruence_b hk (by omega) hN
    have hnsq : ¬ ∃ a : ℕ, N = a ^ 2 := not_square_of_mod_four_eq_three (by omega)
    have hr1 : rCount 1 N = 0 := by rw [rCount_one_eq_ite hN, ite_eq_right hnsq]
    have hr2 : rCount 2 N = 0 := rCount_two_eq_zero_of_mod_four_eq_three (by omega)
    have hr4 : 4 ∣ rCount 4 N := four_dvd_rCount_four_of_r1_r2_zero hN hr1 hr2
    have h2N : ¬ (2 ∣ N) := by omega
    have hsign : (-1 : ℤ) ^ N = -1 := Odd.neg_one_pow ⟨4 * n + 1, by omega⟩
    rw [hr1, hr2, ite_eq_right h2N, hsign] at hmb
    simp only [Nat.cast_zero, mul_zero, zero_add, add_zero] at hmb
    refine hmb.trans ?_
    rw [Int.modEq_zero_iff_dvd]
    obtain ⟨u, hu_odd, hku⟩ := eq_two_pow_mul_odd hk
    obtain ⟨v, hv_odd, hv_eq⟩ := eight_mul_choose_three_eq_odd hk hα
    obtain ⟨hdev, hr3_par⟩ := rCount_three_mod_two_of_mod_eight_eq_three (N := N) (by omega)
    rcases hc4_16 with ⟨q4, hq4⟩
    rcases hr4 with ⟨t4, ht4⟩
    have ht_4 : (2 : ℤ) ^ (α + 4) ∣ (-1 : ℤ) * (16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ)) := by
      refine ⟨-(q4 * (t4 : ℤ)), ?_⟩
      rw [hq4, ht4, show α + 4 = (α + 2) + 2 by omega, pow_add]; push_cast; ring
    have hrem : (-1 : ℤ) * (8 * (Nat.choose k 3 : ℤ) * (rCount 3 N : ℤ) +
          16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ)) + 4 * (k : ℤ) * (N.divisors.card : ℤ) =
        (-1 : ℤ) * (16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ)) +
        (4 * (k : ℤ) * (N.divisors.card : ℤ) - 8 * (Nat.choose k 3 : ℤ) * (rCount 3 N : ℤ)) := by ring
    rw [hrem]
    refine dvd_add ht_4 ?_
    rcases hdev with ⟨half, hhalf⟩
    have hdiv2 : N.divisors.card / 2 = half := by omega
    rw [hdiv2] at hr3_par
    have hdiff_even : (2 : ℤ) ∣ ((u : ℤ) * (half : ℤ) - (v : ℤ) * (rCount 3 N : ℤ)) := by
      rcases hu_odd with ⟨u', rfl⟩
      rcases hv_odd with ⟨v', rfl⟩
      have hsub : (2 : ℤ) ∣ ((half : ℤ) - (rCount 3 N : ℤ)) := by omega
      rcases hsub with ⟨d, hd⟩
      refine ⟨(u' : ℤ) * (half : ℤ) - (v' : ℤ) * (rCount 3 N : ℤ) + d, ?_⟩
      push_cast; linarith
    rcases hdiff_even with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have h8v : (8 : ℤ) * (Nat.choose k 3 : ℤ) = (2 : ℤ) ^ (α + 3) * (v : ℤ) := by
      exact_mod_cast hv_eq
    have h4k : (4 : ℤ) * (k : ℤ) * (N.divisors.card : ℤ) = (2 : ℤ) ^ (α + 3) * ((u : ℤ) * (half : ℤ)) := by
      rw [hku, hhalf, show α + 3 = α + 2 + 1 by omega, pow_add, pow_add]
      push_cast; ring
    rw [h4k, h8v, mul_assoc, ← mul_sub, hw, pow_succ]; ring

/-! ### Theorems 1.4, 1.5, 1.6 (`thm_c1`, `thm_c2`, `thm_c3`) -/

theorem thm_c1_proof (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (_hj : 1 ≤ j) (n : ℕ) :
    Mk k (4 ^ j * (4 * n + 3)) ≡ 0 [ZMOD (2 ^ (padicValNat 2 k + 3) : ℤ)] := by
  set α := padicValNat 2 k
  set m := 4 * n + 3
  set N := 4 ^ j * m
  have hm1 : 1 ≤ m := by omega
  have hN : 1 ≤ N := Nat.mul_pos (pow_pos (by decide) j) hm1
  have hm_nsq : ¬ ∃ a : ℕ, m = a ^ 2 := not_square_of_mod_four_eq_three (by omega)
  have hr1m : rCount 1 m = 0 := by rw [rCount_one_eq_ite hm1, ite_eq_right hm_nsq]
  have hr2m : rCount 2 m = 0 := rCount_two_eq_zero_of_mod_four_eq_three (by omega)
  have hr1 : rCount 1 N = 0 := by rw [rCount_four_pow_mul (by omega), hr1m]
  have hr2 : rCount 2 N = 0 := by rw [rCount_four_pow_mul (by omega), hr2m]
  have hr4 : 4 ∣ rCount 4 N := four_dvd_rCount_four_of_r1_r2_zero hN hr1 hr2
  have hN_nsq : ¬ ∃ a : ℕ, N = a ^ 2 := by
    intro hsq
    rw [rCount_one_eq_ite hN, ite_eq_left hsq] at hr1; omega
  have hdev : Even N.divisors.card := even_card_divisors_of_not_square hN hN_nsq
  have hm_a := master_congruence_a hk hN
  rw [hr1, hr2] at hm_a
  simp only [Nat.cast_zero, mul_zero, zero_add, add_zero] at hm_a
  refine hm_a.trans ?_
  rw [Int.modEq_zero_iff_dvd]
  have hc4 : (2 : ℤ) ^ (α + 2) ∣ 16 * (Nat.choose k 4 : ℤ) := by
    exact_mod_cast dvd_sixteen_mul_choose_four hk
  have hk_dvd : (2 : ℤ) ^ α ∣ (k : ℤ) := by
    exact_mod_cast two_pow_padicValNat_dvd (by omega : k ≠ 0)
  rcases hc4 with ⟨q4, hq4⟩; rcases hr4 with ⟨t4, ht4⟩
  rcases hk_dvd with ⟨qk, hqk⟩; rcases hdev with ⟨td, htd⟩
  have ht4' : (2 : ℤ) ^ (α + 3) ∣ 16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ) := by
    refine ⟨2 * q4 * (t4 : ℤ), ?_⟩; rw [hq4, ht4, pow_succ]; push_cast; ring
  have htd' : (2 : ℤ) ^ (α + 3) ∣ 4 * (k : ℤ) * (N.divisors.card : ℤ) := by
    refine ⟨qk * (td : ℤ), ?_⟩; rw [hqk, htd, pow_add]; push_cast; ring
  exact dvd_add (dvd_mul_of_dvd_right ht4' _) htd'

theorem thm_c2_proof (k : ℕ) (hk : 1 ≤ k) (hα : 2 ≤ padicValNat 2 k) (j : ℕ) (hj : 1 ≤ j) (n : ℕ) :
    Mk k (4 ^ j * (8 * n + 3)) ≡ 0 [ZMOD (2 ^ (padicValNat 2 k + 4) : ℤ)] := by
  set α := padicValNat 2 k
  set m := 8 * n + 3
  set N := 4 ^ j * m
  have hm1 : 1 ≤ m := by omega
  have hN : 1 ≤ N := Nat.mul_pos (pow_pos (by decide) j) hm1
  have hm_odd : Odd m := ⟨4 * n + 1, by omega⟩
  have h4j : 4 ^ j = 2 ^ (2 * j) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  have hdN : N.divisors.card = (2 * j + 1) * m.divisors.card := by
    dsimp only [N]; rw [h4j, divisors_two_pow_mul hm_odd]
  have h2N : 2 ∣ N := by
    dsimp only [N]; rw [h4j]
    have h2 : 2 ^ 1 ∣ 2 ^ (2 * j) := Nat.pow_dvd_pow 2 (by omega)
    exact dvd_mul_of_dvd_left (by simpa using h2) m
  have hN2_eq : N / 2 = 2 ^ (2 * j - 1) * m := by
    have hmul : N = 2 * (2 ^ (2 * j - 1) * m) := by
      dsimp only [N]; rw [h4j, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
  have hdN2 : (N / 2).divisors.card = 2 * j * m.divisors.card := by
    rw [hN2_eq, divisors_two_pow_mul hm_odd, Nat.sub_add_cancel (by omega)]
  have hN_even : Even N := even_iff_two_dvd.mpr h2N
  have hsign : (-1 : ℤ) ^ N = 1 := Even.neg_one_pow hN_even
  have hm_nsq : ¬ ∃ a : ℕ, m = a ^ 2 := not_square_of_mod_four_eq_three (by omega)
  have hr1m : rCount 1 m = 0 := by rw [rCount_one_eq_ite hm1, ite_eq_right hm_nsq]
  have hr2m : rCount 2 m = 0 := rCount_two_eq_zero_of_mod_four_eq_three (by omega)
  have hr1 : rCount 1 N = 0 := by rw [rCount_four_pow_mul (by omega), hr1m]
  have hr2 : rCount 2 N = 0 := by rw [rCount_four_pow_mul (by omega), hr2m]
  have hr3 : rCount 3 N = rCount 3 m := rCount_four_pow_mul (by omega)
  have hr4 : 4 ∣ rCount 4 N := four_dvd_rCount_four_of_r1_r2_zero hN hr1 hr2
  have hmb := master_congruence_b hk (by omega) hN
  rw [hr1, hr2, hsign, one_mul, ite_eq_left h2N] at hmb
  simp only [Nat.cast_zero, mul_zero, zero_add] at hmb
  refine hmb.trans ?_
  rw [Int.modEq_zero_iff_dvd]
  have hc4 : (2 : ℤ) ^ (α + 2) ∣ 16 * (Nat.choose k 4 : ℤ) := by
    exact_mod_cast dvd_sixteen_mul_choose_four hk
  have hc2 : (2 : ℤ) ^ (α + 3) ∣ 16 * (Nat.choose k 2 : ℤ) := by
    exact_mod_cast dvd_sixteen_mul_choose_two hk
  rcases hc4 with ⟨q4, hq4⟩; rcases hr4 with ⟨t4, ht4⟩
  rcases hc2 with ⟨q2, hq2⟩
  have ht4' : (2 : ℤ) ^ (α + 4) ∣ 16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ) := by
    refine ⟨q4 * (t4 : ℤ), ?_⟩
    rw [hq4, ht4, show α + 4 = (α + 2) + 2 by omega, pow_add]; push_cast; ring
  have htd2' : (2 : ℤ) ^ (α + 4) ∣ 16 * (Nat.choose k 2 : ℤ) * ((N / 2).divisors.card : ℤ) := by
    refine ⟨q2 * (j : ℤ) * (m.divisors.card : ℤ), ?_⟩
    rw [hq2, hdN2, pow_succ]; push_cast; ring
  have hrew : 8 * (Nat.choose k 3 : ℤ) * (rCount 3 N : ℤ) +
        16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ) +
        4 * (k : ℤ) * (N.divisors.card : ℤ) +
        16 * (Nat.choose k 2 : ℤ) * ((N / 2).divisors.card : ℤ) =
      (16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ) +
        16 * (Nat.choose k 2 : ℤ) * ((N / 2).divisors.card : ℤ)) +
      (8 * (Nat.choose k 3 : ℤ) * (rCount 3 N : ℤ) + 4 * (k : ℤ) * (N.divisors.card : ℤ)) := by ring
  rw [hrew]
  refine dvd_add (dvd_add ht4' htd2') ?_
  obtain ⟨u, hu_odd, hku⟩ := eq_two_pow_mul_odd hk
  obtain ⟨v, hv_odd, hv_eq⟩ := eight_mul_choose_three_eq_odd hk hα
  obtain ⟨hdm_ev, hr3_par⟩ := rCount_three_mod_two_of_mod_eight_eq_three (N := m) (by omega)
  rcases hdm_ev with ⟨half, hhalf⟩
  have hdiv_m : m.divisors.card / 2 = half := by omega
  rw [hdiv_m] at hr3_par
  have hsum_even : (2 : ℤ) ∣ ((v : ℤ) * (rCount 3 m : ℤ) + (u : ℤ) * ((2 * j + 1 : ℕ) : ℤ) * (half : ℤ)) := by
    rcases hu_odd with ⟨u', rfl⟩; rcases hv_odd with ⟨v', rfl⟩
    push_cast
    have : ((2 * v' + 1 : ℤ) * (rCount 3 m : ℤ) + (2 * u' + 1 : ℤ) * (2 * (j : ℤ) + 1) * (half : ℤ)) =
        2 * (v' * (rCount 3 m : ℤ) + (u' * (2 * (j : ℤ) + 1) + (j : ℤ)) * (half : ℤ)) +
        ((rCount 3 m : ℤ) + (half : ℤ)) := by ring
    rw [this]
    omega
  rcases hsum_even with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  have h8v : (8 : ℤ) * (Nat.choose k 3 : ℤ) = (2 : ℤ) ^ (α + 3) * (v : ℤ) := by exact_mod_cast hv_eq
  have h4k : (4 : ℤ) * (k : ℤ) * (N.divisors.card : ℤ) =
      (2 : ℤ) ^ (α + 3) * ((u : ℤ) * ((2 * j + 1 : ℕ) : ℤ) * (half : ℤ)) := by
    rw [hku, hdN, hhalf, show α + 3 = α + 2 + 1 by omega, pow_add, pow_add]
    push_cast; ring
  rw [hr3, h8v, h4k, mul_assoc, ← mul_add, hw, pow_succ]; ring

theorem thm_c3_proof (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (_hj : 1 ≤ j) (n : ℕ) :
    let α := padicValNat 2 k
    Mk k (4 ^ j * (8 * n + 6)) ≡ 0 [ZMOD (2 ^ (α + 3) : ℤ)] ∧
    (1 ≤ α → Mk k (4 ^ j * (16 * n + 14)) ≡ 0 [ZMOD (2 ^ (α + 4) : ℤ)]) := by
  intro α
  constructor
  · set m := 8 * n + 6
    set N := 4 ^ j * m
    have hm1 : 1 ≤ m := by omega
    have hN : 1 ≤ N := Nat.mul_pos (pow_pos (by decide) j) hm1
    have hm_nsq : ¬ ∃ a : ℕ, m = a ^ 2 := not_square_of_mod_four_eq_two (by omega)
    have hr1m : rCount 1 m = 0 := by rw [rCount_one_eq_ite hm1, ite_eq_right hm_nsq]
    have hr2m : rCount 2 m = 0 := rCount_two_eq_zero_of_mod_eight_eq_six (by omega)
    have hr1 : rCount 1 N = 0 := by rw [rCount_four_pow_mul (by omega), hr1m]
    have hr2 : rCount 2 N = 0 := by rw [rCount_four_pow_mul (by omega), hr2m]
    have hr4 : 4 ∣ rCount 4 N := four_dvd_rCount_four_of_r1_r2_zero hN hr1 hr2
    have hN_nsq : ¬ ∃ a : ℕ, N = a ^ 2 := by
      intro hsq; rw [rCount_one_eq_ite hN, ite_eq_left hsq] at hr1; omega
    have hdev : Even N.divisors.card := even_card_divisors_of_not_square hN hN_nsq
    have hma := master_congruence_a hk hN
    rw [hr1, hr2] at hma
    simp only [Nat.cast_zero, mul_zero, zero_add, add_zero] at hma
    refine hma.trans ?_
    rw [Int.modEq_zero_iff_dvd]
    have hc4 : (2 : ℤ) ^ (α + 2) ∣ 16 * (Nat.choose k 4 : ℤ) := by
      exact_mod_cast dvd_sixteen_mul_choose_four hk
    have hk_dvd : (2 : ℤ) ^ α ∣ (k : ℤ) := by
      exact_mod_cast two_pow_padicValNat_dvd (by omega : k ≠ 0)
    rcases hc4 with ⟨q4, hq4⟩; rcases hr4 with ⟨t4, ht4⟩
    rcases hk_dvd with ⟨qk, hqk⟩; rcases hdev with ⟨td, htd⟩
    have ht4' : (2 : ℤ) ^ (α + 3) ∣ 16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ) := by
      refine ⟨2 * q4 * (t4 : ℤ), ?_⟩; rw [hq4, ht4, pow_succ]; push_cast; ring
    have htd' : (2 : ℤ) ^ (α + 3) ∣ 4 * (k : ℤ) * (N.divisors.card : ℤ) := by
      refine ⟨qk * (td : ℤ), ?_⟩; rw [hqk, htd, pow_add]; push_cast; ring
    exact dvd_add (dvd_mul_of_dvd_right ht4' _) htd'
  · intro hα
    set t := 8 * n + 7
    set m := 16 * n + 14
    set N := 4 ^ j * m
    have hm_eq : m = 2 * t := by omega
    have hm1 : 1 ≤ m := by omega
    have ht1 : 1 ≤ t := by omega
    have hN : 1 ≤ N := Nat.mul_pos (pow_pos (by decide) j) hm1
    have ht_odd : Odd t := ⟨4 * n + 3, by omega⟩
    have ht_nsq : ¬ ∃ a : ℕ, t = a ^ 2 := not_square_of_mod_four_eq_three (by omega)
    have hdt_even : Even t.divisors.card := even_card_divisors_of_not_square ht1 ht_nsq
    have hN_pow : N = 2 ^ (2 * j + 1) * t := by
      dsimp only [N]; rw [hm_eq, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, pow_succ]; ring
    have hdN : N.divisors.card = (2 * j + 2) * t.divisors.card := by
      rw [hN_pow, divisors_two_pow_mul ht_odd]
    have h2N : 2 ∣ N := by rw [hN_pow, pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _
    have hN2_pow : N / 2 = 2 ^ (2 * j) * t := by
      have hmul : N = 2 * (2 ^ (2 * j) * t) := by rw [hN_pow, pow_succ']; ring
      rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
    have hdN2 : (N / 2).divisors.card = (2 * j + 1) * t.divisors.card := by
      rw [hN2_pow, divisors_two_pow_mul ht_odd]
    have hm_nsq : ¬ ∃ a : ℕ, m = a ^ 2 := not_square_of_mod_four_eq_two (by omega)
    have hr1m : rCount 1 m = 0 := by rw [rCount_one_eq_ite hm1, ite_eq_right hm_nsq]
    have hr2m : rCount 2 m = 0 := rCount_two_eq_zero_of_mod_eight_eq_six (by omega)
    have hr1 : rCount 1 N = 0 := by rw [rCount_four_pow_mul (by omega), hr1m]
    have hr2 : rCount 2 N = 0 := by rw [rCount_four_pow_mul (by omega), hr2m]
    have hr4 : 4 ∣ rCount 4 N := four_dvd_rCount_four_of_r1_r2_zero hN hr1 hr2
    have hr3_even : Even (rCount 3 N) := by
      rw [rCount_four_pow_mul (by omega), Nat.even_iff,
        rCount_three_mod_two_of_mod_eight_eq_six (by omega)]
      have hdiv : m / 2 = t := by omega
      rw [hdiv, rCount_three_eq_zero_of_mod_eight_eq_seven (by omega)]
    have hmb := master_congruence_b hk hα hN
    rw [hr1, hr2, ite_eq_left h2N] at hmb
    simp only [Nat.cast_zero, mul_zero, zero_add] at hmb
    refine hmb.trans ?_
    rw [Int.modEq_zero_iff_dvd]
    have hc2 : (2 : ℤ) ^ (α + 3) ∣ 16 * (Nat.choose k 2 : ℤ) := by
      exact_mod_cast dvd_sixteen_mul_choose_two hk
    have hc3 : (2 : ℤ) ^ (α + 3) ∣ 8 * (Nat.choose k 3 : ℤ) := by
      exact_mod_cast dvd_eight_mul_choose_three hk
    have hc4 : (2 : ℤ) ^ (α + 2) ∣ 16 * (Nat.choose k 4 : ℤ) := by
      exact_mod_cast dvd_sixteen_mul_choose_four hk
    have hk_dvd : (2 : ℤ) ^ α ∣ (k : ℤ) := by
      exact_mod_cast two_pow_padicValNat_dvd (by omega : k ≠ 0)
    rcases hc3 with ⟨q3, hq3⟩; rcases hr3_even with ⟨t3, ht3⟩
    rcases hc4 with ⟨q4, hq4⟩; rcases hr4 with ⟨t4, ht4⟩
    rcases hk_dvd with ⟨qk, hqk⟩; rcases hdt_even with ⟨td, htd⟩
    rcases hc2 with ⟨q2, hq2⟩
    have ht3' : (2 : ℤ) ^ (α + 4) ∣ 8 * (Nat.choose k 3 : ℤ) * (rCount 3 N : ℤ) := by
      refine ⟨q3 * (t3 : ℤ), ?_⟩; rw [hq3, ht3, pow_succ]; push_cast; ring
    have ht4' : (2 : ℤ) ^ (α + 4) ∣ 16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ) := by
      refine ⟨q4 * (t4 : ℤ), ?_⟩
      rw [hq4, ht4, show α + 4 = (α + 2) + 2 by omega, pow_add]; push_cast; ring
    have htd' : (2 : ℤ) ^ (α + 4) ∣ 4 * (k : ℤ) * (N.divisors.card : ℤ) := by
      refine ⟨qk * ((j + 1 : ℕ) : ℤ) * (td : ℤ), ?_⟩
      rw [hqk, hdN, htd, pow_add]; push_cast; ring
    have htd2' : (2 : ℤ) ^ (α + 4) ∣ 16 * (Nat.choose k 2 : ℤ) * ((N / 2).divisors.card : ℤ) := by
      refine ⟨q2 * ((2 * j + 1 : ℕ) : ℤ) * (td : ℤ), ?_⟩
      rw [hq2, hdN2, htd, pow_succ]; push_cast; ring
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_add ht3' ht4') _) htd') htd2'

/-! ### Theorem 1.7 (`thm_square`) -/

private lemma not_both_sq_and_two_sq {N : ℕ} (hN : 1 ≤ N) :
    ¬ ((∃ a : ℕ, N = a ^ 2) ∧ (∃ b : ℕ, N = 2 * b ^ 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have ha0 : a ≠ 0 := by intro h; subst h; simp at ha; omega
  have hb0 : b ≠ 0 := by intro h; subst h; simp at hb; omega
  have h1 : padicValNat 2 N = 2 * padicValNat 2 a := by
    rw [ha, sq, padicValNat.mul ha0 ha0]; ring
  have h2 : padicValNat 2 N = 1 + 2 * padicValNat 2 b := by
    rw [hb, sq, padicValNat.mul (by decide) (mul_ne_zero hb0 hb0),
      padicValNat.self (by decide), padicValNat.mul hb0 hb0]; ring
  omega

theorem thm_square_proof (k : ℕ) (hk : 1 ≤ k) (N : ℕ) (hN : 1 ≤ N) :
    let α := padicValNat 2 k
    Mk k N ≡ (2 ^ (α + 1) : ℤ) [ZMOD (2 ^ (α + 2) : ℤ)] ↔
      (∃ a : ℕ, N = a ^ 2) ∨ (Even k ∧ ∃ a : ℕ, N = 2 * a ^ 2) := by
  intro α
  obtain ⟨u, hu_odd, hku⟩ := eq_two_pow_mul_odd hk
  have hm := modEq_of_dvd_pow (show α + 2 ≤ α + 3 by omega) (master_congruence_a hk hN)
  -- Reduce hm mod 2^(α+2): Mk k N ≡ 2^(α+1) * (r1 + (k - 1) * r2) [ZMOD 2^(α+2)]
  have hred : Mk k N ≡ (2 ^ (α + 1) : ℤ) * ((rCount 1 N : ℤ) + ((k - 1 : ℕ) : ℤ) * (rCount 2 N : ℤ))
      [ZMOD (2 ^ (α + 2) : ℤ)] := by
    refine hm.trans ?_
    rw [Int.modEq_iff_dvd]
    have hc4 : (2 : ℤ) ^ (α + 2) ∣ 16 * (Nat.choose k 4 : ℤ) := by
      exact_mod_cast dvd_sixteen_mul_choose_four hk
    have h4k : (2 : ℤ) ^ (α + 2) ∣ 4 * (k : ℤ) := by
      refine ⟨u, ?_⟩; rw [hku, pow_add]; push_cast; ring
    rw [two_mul_choose_two_eq k hk]
    have hsub_cast : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by rw [Nat.cast_sub hk, Nat.cast_one]
    rw [hsub_cast]
    have h2k_eq : 2 * (k : ℤ) = (2 : ℤ) ^ (α + 1) * (u : ℤ) := by
      rw [hku, pow_succ]; push_cast; ring
    rcases hc4 with ⟨q4, hq4⟩
    rcases h4k with ⟨q4k, hq4k⟩
    have hsign_u_odd : (2 : ℤ) ∣ (1 - (-1 : ℤ) ^ N * (u : ℤ)) := by
      rcases hu_odd with ⟨u', rfl⟩
      rcases neg_one_pow_eq_or ℤ N with hs | hs <;> (rw [hs]; push_cast; omega)
    rcases hsign_u_odd with ⟨su, hsu⟩
    refine ⟨su * ((rCount 1 N : ℤ) + ((k - 1 : ℕ) : ℤ) * (rCount 2 N : ℤ)) -
        (-1 : ℤ) ^ N * q4 * (rCount 4 N : ℤ) - q4k * (N.divisors.card : ℤ), ?_⟩
    rw [hq4, hq4k, h2k_eq]
    have hpow : (2 : ℤ) ^ (α + 2) = (2 : ℤ) ^ (α + 1) * 2 := by rw [pow_succ]
    symm
    calc (2 : ℤ) ^ (α + 2) * (su * ((rCount 1 N : ℤ) + ((k - 1 : ℕ) : ℤ) * (rCount 2 N : ℤ)) -
            (-1 : ℤ) ^ N * q4 * (rCount 4 N : ℤ) - q4k * (N.divisors.card : ℤ))
        = (2 : ℤ) ^ (α + 1) * (2 * su) * ((rCount 1 N : ℤ) + ((k - 1 : ℕ) : ℤ) * (rCount 2 N : ℤ)) -
          (-1 : ℤ) ^ N * ((2 : ℤ) ^ (α + 2) * q4) * (rCount 4 N : ℤ) -
          ((2 : ℤ) ^ (α + 2) * q4k) * (N.divisors.card : ℤ) := by rw [hpow]; ring
      _ = _ := by rw [← hsu]; ring
  -- Mk k N ≡ 2^(α+1) [ZMOD 2^(α+2)] ↔ Odd (r1 + (k - 1) * r2)
  have hiff_odd : Mk k N ≡ (2 ^ (α + 1) : ℤ) [ZMOD (2 ^ (α + 2) : ℤ)] ↔
      Odd (rCount 1 N + (k - 1) * rCount 2 N) := by
    have h1 : Mk k N ≡ (2 ^ (α + 1) : ℤ) [ZMOD (2 ^ (α + 2) : ℤ)] ↔
        (2 ^ (α + 1) : ℤ) * ((rCount 1 N : ℤ) + ((k - 1 : ℕ) : ℤ) * (rCount 2 N : ℤ)) ≡
          (2 ^ (α + 1) : ℤ) [ZMOD (2 ^ (α + 2) : ℤ)] :=
      ⟨fun h => hred.symm.trans h, fun h => hred.trans h⟩
    rw [h1, Int.modEq_iff_dvd]
    constructor
    · rintro ⟨q, hq⟩
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (α + 1) := by positivity
      have hmul : (2 : ℤ) ^ (α + 1) * (1 - ((rCount 1 N : ℤ) + ((k - 1 : ℕ) : ℤ) * (rCount 2 N : ℤ))) =
          (2 : ℤ) ^ (α + 1) * (2 * q) := by
        rw [show (2 : ℤ) ^ (α + 2) = (2 : ℤ) ^ (α + 1) * 2 by rw [pow_succ]] at hq
        linarith
      have hdiff := mul_left_cancel₀ (ne_of_gt hpos) hmul
      rw [Nat.odd_iff]; omega
    · rintro ⟨t, ht⟩
      refine ⟨-(t : ℤ), ?_⟩
      rw [pow_succ]
      have hcast : ((rCount 1 N : ℤ) + ((k - 1 : ℕ) : ℤ) * (rCount 2 N : ℤ)) = 2 * (t : ℤ) + 1 := by
        exact_mod_cast ht
      rw [hcast]; ring
  rw [hiff_odd]
  have hr1_odd : Odd (rCount 1 N) ↔ ∃ a : ℕ, N = a ^ 2 := by
    rw [rCount_one_eq_ite hN]
    split_ifs with h <;> simp [h]
  have hr2_odd : Odd (rCount 2 N) ↔ ∃ a : ℕ, N = 2 * a ^ 2 := by
    rw [odd_rCount_two_iff hN]
    constructor
    · rintro ⟨a, _, ha⟩; exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_, ha⟩
      by_contra h0; have : a = 0 := by omega
      subst this; simp at ha; omega
  have hdisj := not_both_sq_and_two_sq hN
  rcases Nat.even_or_odd k with hk_ev | hk_odd
  · have hk1_odd : Odd (k - 1) := by rcases hk_ev with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
    constructor
    · intro hsum
      by_cases h1 : Odd (rCount 1 N)
      · exact Or.inl (hr1_odd.mp h1)
      · right; refine ⟨hk_ev, hr2_odd.mp ?_⟩
        rw [Nat.not_odd_iff_even] at h1
        have h2 : Odd ((k - 1) * rCount 2 N) := by
          rcases h1 with ⟨a, ha⟩; rcases hsum with ⟨b, hb⟩; rw [Nat.odd_iff]; omega
        exact (Nat.odd_mul.mp h2).2
    · rintro (hsq | ⟨_, h2sq⟩)
      · have h1 := hr1_odd.mpr hsq
        have h2 : Even (rCount 2 N) := by
          rw [← Nat.not_odd_iff_even, hr2_odd]; exact fun h => hdisj ⟨hsq, h⟩
        rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
        exact ⟨a + (k - 1) * b, by rw [ha, hb]; ring⟩
      · have h2 := hr2_odd.mpr h2sq
        have h1 : Even (rCount 1 N) := by
          rw [← Nat.not_odd_iff_even, hr1_odd]; exact fun h => hdisj ⟨h, h2sq⟩
        have hprod := hk1_odd.mul h2
        rcases h1 with ⟨a, ha⟩; rcases hprod with ⟨b, hb⟩
        exact ⟨a + b, by omega⟩
  · have hk1_ev : Even (k - 1) := by rcases hk_odd with ⟨t, rfl⟩; exact ⟨t, by omega⟩
    have hnot_ev : ¬ Even k := Nat.not_even_iff_odd.mpr hk_odd
    simp only [hnot_ev, false_and, or_false]
    rw [← hr1_odd]
    rcases hk1_ev with ⟨t, ht⟩
    rw [ht]
    constructor
    · rintro ⟨s, hs⟩
      have hmul : (t + t) * rCount 2 N = 2 * (t * rCount 2 N) := by ring
      rw [hmul] at hs
      rw [Nat.odd_iff]; omega
    · rintro ⟨s, hs⟩; exact ⟨s + t * rCount 2 N, by rw [hs]; ring⟩

/-! ### Theorem 1.8 (`thm_orbits`) -/

theorem thm_orbits_proof (k : ℕ) (hk : 1 ≤ k) (N : ℕ) (hN : 1 ≤ N) :
    let α := padicValNat 2 k
    Mk k N ≡ 2 * (k : ℤ) * (eps k N * (rCount 1 N : ℤ) + ((k : ℤ) - 1) * (rCount 2 N : ℤ))
        [ZMOD (2 ^ (α + 3) : ℤ)] ∧
    Mk k N ≡ (k : ℤ) * M1 N +
        4 * (-1 : ℤ) ^ N * (Nat.choose k 2 : ℤ) * (rCount 2 N : ℤ) +
        8 * (Nat.choose k 3 : ℤ) * (rCount 3 N : ℤ) +
        16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ)
        [ZMOD (2 ^ (α + 4) : ℤ)] := by
  intro α
  refine ⟨?_, orbits_congruence_four hk hN⟩
  -- Prove eq:orbits3 directly from master_congruence_a!
  have hma := master_congruence_a hk hN
  refine hma.trans ?_
  rw [two_mul_choose_two_eq k hk]
  obtain ⟨u, hu_odd, hku⟩ := eq_two_pow_mul_odd hk
  -- 1) Compare (-1)^N * 2k(k-1) r_2(N) with 2k(k-1) r_2(N) mod 2^(α+3)
  have hr2_mod : (-1 : ℤ) ^ N * (2 * (k : ℤ) * ((k : ℤ) - 1) * (rCount 2 N : ℤ)) ≡
      2 * (k : ℤ) * ((k : ℤ) - 1) * (rCount 2 N : ℤ) [ZMOD (2 ^ (α + 3) : ℤ)] := by
    rcases Nat.even_or_odd N with hNe | hNo
    · rw [Even.neg_one_pow hNe, one_mul]
    · rw [Odd.neg_one_pow hNo]
      have hr2_ev := even_rCount_two_of_odd hNo
      rw [Int.modEq_iff_dvd]
      rcases hr2_ev with ⟨t, ht⟩
      refine ⟨(u : ℤ) * ((k : ℤ) - 1) * (t : ℤ), ?_⟩
      rw [hku, ht, pow_add]; push_cast; ring
  -- 2) Replace 4k d(N) with 4k r_1(N) mod 2^(α+3) (since d(N) ≡ r_1(N) mod 2)
  have hd_mod : 4 * (k : ℤ) * (N.divisors.card : ℤ) ≡
      4 * (k : ℤ) * (rCount 1 N : ℤ) [ZMOD (2 ^ (α + 3) : ℤ)] := by
    have hpar := rCount_one_mod_two_eq_divisors hN
    have hdiff_ev : (2 : ℤ) ∣ ((rCount 1 N : ℤ) - (N.divisors.card : ℤ)) := by omega
    rcases hdiff_ev with ⟨t, ht⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨(u : ℤ) * t, ?_⟩
    rw [hku, pow_add]
    symm
    calc (2 : ℤ) ^ α * 2 ^ 3 * ((u : ℤ) * t) = 4 * ((2 ^ α * u : ℕ) : ℤ) * (2 * t) := by push_cast; ring
      _ = _ := by rw [← ht]; ring
  -- 3) Replace (-1)^N * 16 C(k,4) r_4(N) with (if Even N ∧ 4 ∣ k then 4k r_1(N) else 0) mod 2^(α+3)
  have hr4_mod : (-1 : ℤ) ^ N * (16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ)) ≡
      (if Even N ∧ 4 ∣ k then 4 * (k : ℤ) * (rCount 1 N : ℤ) else 0) [ZMOD (2 ^ (α + 3) : ℤ)] := by
    by_cases h4k : 4 ∣ k
    · have hα2 : 2 ≤ α := (dvd_iff_padicValNat_le (by omega : k ≠ 0)).mp (by simpa using h4k)
      obtain ⟨w, hw_odd, hw_eq⟩ := sixteen_mul_choose_four_eq_odd hk hα2
      have h16w : (16 : ℤ) * (Nat.choose k 4 : ℤ) = (2 : ℤ) ^ (α + 2) * (w : ℤ) := by exact_mod_cast hw_eq
      rw [h16w]
      by_cases hNe : Even N
      · rw [ite_eq_left ⟨hNe, h4k⟩, Even.neg_one_pow hNe, one_mul]
        -- Need: 2^(α+2) * w * r4 ≡ 4k * r1 = 2^(α+2) * u * r1 [ZMOD 2^(α+3)]
        -- Since u, w are odd, this holds iff r4 % 2 = r1 % 2 when N is even!
        -- Check! When N is even: N is a square ↔ N = 4 a^2 (a ≥ 1) ↔ Odd (rCount 4 N)!
        have hr4_r1 : rCount 4 N % 2 = rCount 1 N % 2 := by
          have hiff : Odd (rCount 4 N) ↔ Odd (rCount 1 N) := by
            rw [odd_rCount_four_iff hN, rCount_one_eq_ite hN]
            split_ifs with hsq
            · simp only [Nat.odd_iff, iff_true]
              rcases hsq with ⟨a, ha⟩
              have ha_even : 2 ∣ a := by
                rcases hNe with ⟨m, hm⟩
                have : a ^ 2 % 2 = 0 := by omega
                have h2 := Nat.mod_two_eq_zero_or_one a
                rcases h2 with h0 | h1
                · exact Nat.dvd_of_mod_eq_zero h0
                · rw [sq, Nat.mul_mod, h1] at this; omega
              rcases ha_even with ⟨b, rfl⟩
              have hb1 : 1 ≤ b := by
                by_contra h0
                have hb0 : b = 0 := by omega
                subst hb0; simp at ha; omega
              exact ⟨b, hb1, by rw [ha]; ring⟩
            · simp only [Nat.odd_iff, Nat.zero_mod]
              exact ⟨fun ⟨b, _, hb⟩ => absurd ⟨2 * b, by rw [hb]; ring⟩ hsq, fun h => by omega⟩
          by_cases h4o : Odd (rCount 4 N)
          · have h1o := hiff.mp h4o
            rw [Nat.odd_iff] at h4o h1o; omega
          · have h1e : ¬ Odd (rCount 1 N) := fun h => h4o (hiff.mpr h)
            rw [Nat.not_odd_iff_even, Nat.even_iff] at h4o h1e; omega
        rw [Int.modEq_iff_dvd]
        have hdiff_ev : (2 : ℤ) ∣ ((u : ℤ) * (rCount 1 N : ℤ) - (w : ℤ) * (rCount 4 N : ℤ)) := by
          rcases hu_odd with ⟨u', rfl⟩; rcases hw_odd with ⟨w', rfl⟩
          have hsub : (2 : ℤ) ∣ ((rCount 1 N : ℤ) - (rCount 4 N : ℤ)) := by omega
          rcases hsub with ⟨d, hd⟩
          refine ⟨(u' : ℤ) * (rCount 1 N : ℤ) - (w' : ℤ) * (rCount 4 N : ℤ) + d, ?_⟩
          push_cast; linarith
        rcases hdiff_ev with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have h4k_eq : (4 : ℤ) * (k : ℤ) = (2 : ℤ) ^ (α + 2) * (u : ℤ) := by
          rw [hku, pow_add]; push_cast; ring
        have hpow3 : (2 : ℤ) ^ (α + 3) = (2 : ℤ) ^ (α + 2) * 2 := by rw [pow_succ]
        rw [h4k_eq, hpow3]
        linear_combination (2 : ℤ) ^ (α + 2) * ht
      · rw [ite_eq_right (fun h => hNe h.1)]
        rw [Nat.not_even_iff_odd] at hNe
        have hr4_ev := even_rCount_four_of_odd hNe
        rw [Int.modEq_zero_iff_dvd]
        rcases hr4_ev with ⟨t, ht⟩
        refine ⟨(-1 : ℤ) ^ N * (w : ℤ) * (t : ℤ), ?_⟩
        rw [ht, pow_succ]; push_cast; ring
    · rw [ite_eq_right (fun h => h4k h.2), Int.modEq_zero_iff_dvd]
      have hα1 : α ≤ 1 := by
        by_contra h
        have h2 : 2 ≤ α := by omega
        have : 2 ^ 2 ∣ k := (dvd_iff_padicValNat_le (by omega : k ≠ 0)).mpr h2
        exact h4k (by simpa using this)
      have h16 : (2 : ℤ) ^ (α + 3) ∣ 16 * (Nat.choose k 4 : ℤ) := by
        exact_mod_cast dvd_sixteen_mul_choose_four_of_le_one hk hα1
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h16 _) _
  -- Combine all 3 reductions!
  have hsplit : (-1 : ℤ) ^ N * (2 * (k : ℤ) * (rCount 1 N : ℤ) +
        2 * (k : ℤ) * ((k : ℤ) - 1) * (rCount 2 N : ℤ) +
        16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ)) +
      4 * (k : ℤ) * (N.divisors.card : ℤ) =
      ((-1 : ℤ) ^ N * (2 * (k : ℤ) * (rCount 1 N : ℤ)) + 4 * (k : ℤ) * (N.divisors.card : ℤ) +
        (-1 : ℤ) ^ N * (16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ))) +
      (-1 : ℤ) ^ N * (2 * (k : ℤ) * ((k : ℤ) - 1) * (rCount 2 N : ℤ)) := by ring
  rw [hsplit]
  have hcomb :=
    (((Int.ModEq.refl ((-1 : ℤ) ^ N * (2 * (k : ℤ) * (rCount 1 N : ℤ)))).add hd_mod).add hr4_mod).add hr2_mod
  refine hcomb.trans ?_
  have hgoal_split : 2 * (k : ℤ) * (eps k N * (rCount 1 N : ℤ) + ((k : ℤ) - 1) * (rCount 2 N : ℤ)) =
      2 * (k : ℤ) * eps k N * (rCount 1 N : ℤ) + 2 * (k : ℤ) * ((k : ℤ) - 1) * (rCount 2 N : ℤ) := by ring
  rw [hgoal_split]
  refine Int.ModEq.add_right _ ?_
  -- Check the r_1(N) coefficient mod 2^(α+3):
  -- (-1)^N * 2k + 4k + (if Even N ∧ 4 ∣ k then 4k else 0) ≡ 2k * eps k N [ZMOD 2^(α+3)]
  unfold eps
  by_cases hNe : Even N
  · rw [Even.neg_one_pow hNe, one_mul]
    by_cases h4k : 4 ∣ k
    · simp only [hNe, h4k, and_self, ↓reduceIte, not_true_eq_false, and_false, mul_one]
      rw [Int.modEq_iff_dvd]
      refine ⟨-(u : ℤ) * (rCount 1 N : ℤ), ?_⟩
      rw [hku, pow_add]; push_cast; ring
    · simp only [hNe, h4k, and_false, ↓reduceIte, not_false_eq_true, and_self, add_zero]
      rw [Int.modEq_iff_dvd]
      refine ⟨-(u : ℤ) * (rCount 1 N : ℤ), ?_⟩
      rw [hku, pow_add]; push_cast; ring
  · have hNo : Odd N := Nat.not_even_iff_odd.mp hNe
    rw [Odd.neg_one_pow hNo]
    simp only [hNe, false_and, ↓reduceIte, add_zero, mul_one]
    have hEq : (-1 : ℤ) * (2 * (k : ℤ) * (rCount 1 N : ℤ)) + 4 * (k : ℤ) * (rCount 1 N : ℤ) =
        2 * (k : ℤ) * (rCount 1 N : ℤ) := by ring
    rw [hEq]

end OverpartitionParityBias
