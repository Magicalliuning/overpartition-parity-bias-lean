module

public import OverpartitionParityBias.Defs
public import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

public section

namespace OverpartitionParityBias

/-!
# Sum-of-squares parities, scaling, and Dirichlet's formula for `x^2 + 2 y^2 = N`

Proves:
- `odd_card_divisors_iff_isSquare`: `d(N)` is odd iff `N` is a square.
- Lemma 3.4 (a)–(f) of `arXiv:2612.30858` on `r_1, r_2, r_3, r_4`.
- Lemma 5.1 of `arXiv:2612.30858`: `r_i(4^j m) = r_i(m)` (`i = 1, 2, 3`) and `4 ∣ r_4(4^j m)`
  when `r_1(m) = r_2(m) = 0`.
- `odd_rCount_four_iff`: `Odd (rCount 4 N) ↔ ∃ a, 1 ≤ a ∧ N = 4 * a ^ 2`.
- Dirichlet's formula for `x^2 + 2 y^2 = N` (odd `N`) via the division algorithm in `ℤ[√-2]`.
- Lemma 3.5 of `arXiv:2612.30858`: for `N ≡ 3 (mod 8)`, `Even N.divisors.card` and
  `rCount 3 N ≡ N.divisors.card / 2 [MOD 2]`.
-/

/-! ### Helper: involution parity on Finsets -/

private lemma card_filter_add_not {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card + (S.filter fun x => ¬ p x).card = S.card := by
  have h := Finset.sum_filter_add_sum_filter_not S p (fun _ => (1 : ℕ))
  simpa using h

private lemma card_mod_two_eq_fixed {α : Type*} [DecidableEq α]
    (S : Finset α) (σ : α → α)
    (hmem : ∀ x ∈ S, σ x ∈ S) (hinv : ∀ x ∈ S, σ (σ x) = x) :
    S.card % 2 = (S.filter fun x => σ x = x).card % 2 := by
  have hpart : S.card = (S.filter fun x => σ x = x).card + (S.filter fun x => σ x ≠ x).card :=
    (card_filter_add_not S (fun x => σ x = x)).symm
  suffices heven : Even (S.filter fun x => σ x ≠ x).card by
    rcases heven with ⟨t, ht⟩
    omega
  set T := S.filter fun x => σ x ≠ x
  have hT_mem : ∀ x ∈ T, σ x ∈ T := by
    intro x hx
    simp only [T, Finset.mem_filter] at hx ⊢
    refine ⟨hmem x hx.1, ?_⟩
    intro heq
    rw [hinv x hx.1] at heq
    exact hx.2 heq.symm
  have hT_ne : ∀ x ∈ T, σ x ≠ x := fun x hx => (Finset.mem_filter.mp hx).2
  have hT_inv : ∀ x ∈ T, σ (σ x) = x := fun x hx => hinv x (Finset.mem_filter.mp hx).1
  -- Strong induction on T.card
  suffices hgen : ∀ (n : ℕ) (U : Finset α), U.card = n →
      (∀ x ∈ U, σ x ∈ U) → (∀ x ∈ U, σ (σ x) = x) → (∀ x ∈ U, σ x ≠ x) → Even U.card by
    exact hgen T.card T rfl hT_mem hT_inv hT_ne
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hcard hUm hUi hUne
    by_cases hU : U = ∅
    · subst hU; simp
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hU
      have hsx : σ x ∈ U := hUm x hx
      have hne : σ x ≠ x := hUne x hx
      set U' := (U.erase x).erase (σ x)
      have hcard' : U'.card + 2 = U.card := by
        have h1 : σ x ∈ U.erase x := Finset.mem_erase.mpr ⟨hne, hsx⟩
        have h2 : U'.card + 1 = (U.erase x).card := Finset.card_erase_add_one h1
        have h3 : (U.erase x).card + 1 = U.card := Finset.card_erase_add_one hx
        omega
      have hUm' : ∀ y ∈ U', σ y ∈ U' := by
        intro y hy
        simp only [U', Finset.mem_erase] at hy ⊢
        refine ⟨?_, ?_, hUm y hy.2.2⟩
        · intro heq
          have : y = x := by rw [← hUi y hy.2.2, heq, hUi x hx]
          exact hy.2.1 this
        · intro heq
          have : y = σ x := by rw [← hUi y hy.2.2, heq]
          exact hy.1 this
      have hUi' : ∀ y ∈ U', σ (σ y) = y := fun y hy => hUi y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have hUne' : ∀ y ∈ U', σ y ≠ y := fun y hy => hUne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have hev' : Even U'.card := ih U'.card (by omega) U' rfl hUm' hUi' hUne'
      rcases hev' with ⟨t, ht⟩
      exact ⟨t + 1, by omega⟩

/-! ### Divisors parity -/

lemma odd_card_divisors_iff {N : ℕ} (hN : 1 ≤ N) :
    Odd N.divisors.card ↔ ∃ a : ℕ, N = a ^ 2 := by
  have hN0 : N ≠ 0 := by omega
  have hmod := card_mod_two_eq_fixed N.divisors (fun d => N / d)
    (fun d hd => by
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.div_dvd_of_dvd hd.1, hN0⟩)
    (fun d hd => by
      rw [Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1 hN0)
  rw [Nat.odd_iff, hmod]
  constructor
  · intro hodd
    have hne : (N.divisors.filter fun d => N / d = d).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty] at hodd
      simp at hodd
    obtain ⟨d, hd⟩ := hne
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    refine ⟨d, ?_⟩
    have := Nat.mul_div_cancel' hd.1.1
    rw [hd.2] at this
    rw [sq, this]
  · rintro ⟨a, rfl⟩
    have ha0 : a ≠ 0 := by
      intro h; subst h; simp at hN
    have hfilt : ((a ^ 2).divisors.filter fun d => a ^ 2 / d = d) = {a} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hdiv⟩
        have hmul : d * d = a * a := by
          have := Nat.mul_div_cancel' hdvd
          rw [hdiv] at this
          simpa [sq] using this
        nlinarith
      · rintro rfl
        refine ⟨⟨⟨d, by ring⟩, by positivity⟩, ?_⟩
        rw [sq, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero ha0)]
    rw [hfilt, Finset.card_singleton]

lemma even_card_divisors_of_not_square {N : ℕ} (hN : 1 ≤ N) (hnsq : ¬ ∃ a : ℕ, N = a ^ 2) :
    Even N.divisors.card := by
  rw [← Nat.not_odd_iff_even]
  exact fun h => hnsq ((odd_card_divisors_iff hN).mp h)

/-! ### Elementary properties of `rCount` -/

open scoped Classical in
lemma rCount_one_eq_ite {N : ℕ} (hN : 1 ≤ N) :
    rCount 1 N = if ∃ a : ℕ, N = a ^ 2 then 1 else 0 := by
  unfold rCount
  split_ifs with hsq
  · rcases hsq with ⟨a, rfl⟩
    have ha : 1 ≤ a := by
      by_contra h; push Not at h
      have : a = 0 := by omega
      subst this; simp at hN
    have ha_le : a ≤ a ^ 2 := by nlinarith
    have hset : ((Fintype.piFinset fun _ : Fin 1 => Finset.Icc 1 (a ^ 2)).filter
        (fun f => ∑ i, f i ^ 2 = a ^ 2)) = {fun _ => a} := by
      ext f
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_singleton,
        Fin.sum_univ_one]
      constructor
      · rintro ⟨_, hsum⟩
        ext i; rw [Fin.eq_zero i]
        nlinarith
      · rintro rfl
        exact ⟨fun _ => ⟨ha, ha_le⟩, rfl⟩
    rw [hset, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ hsum
    rw [Fin.sum_univ_one] at hsum
    exact hsq ⟨f 0, hsum.symm⟩

lemma rCount_one_mod_two_eq_divisors {N : ℕ} (hN : 1 ≤ N) :
    rCount 1 N % 2 = N.divisors.card % 2 := by
  rw [rCount_one_eq_ite hN]
  by_cases hsq : ∃ a : ℕ, N = a ^ 2
  · simp only [hsq, ↓reduceIte]
    have := (odd_card_divisors_iff hN).mpr hsq
    rw [Nat.odd_iff] at this
    omega
  · simp only [hsq, ↓reduceIte]
    have := even_card_divisors_of_not_square hN hsq
    rw [Nat.even_iff] at this
    omega

private lemma sq_mod_four (a : ℕ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  have : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases this with h | h | h | h <;>
  · rw [sq, Nat.mul_mod, h]; decide

private lemma sq_mod_eight (a : ℕ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨
      a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;>
  · rw [sq, Nat.mul_mod, h]; decide

lemma not_square_of_mod_four_eq_two {N : ℕ} (h : N % 4 = 2) : ¬ ∃ a : ℕ, N = a ^ 2 := by
  rintro ⟨a, rfl⟩
  have := sq_mod_four a
  omega

lemma not_square_of_mod_four_eq_three {N : ℕ} (h : N % 4 = 3) : ¬ ∃ a : ℕ, N = a ^ 2 := by
  rintro ⟨a, rfl⟩
  have := sq_mod_four a
  omega

lemma not_square_of_mod_eight_eq_five {N : ℕ} (h : N % 8 = 5) : ¬ ∃ a : ℕ, N = a ^ 2 := by
  rintro ⟨a, rfl⟩
  have := sq_mod_eight a
  omega

lemma rCount_two_eq_zero_of_mod_four_eq_three {N : ℕ} (h : N % 4 = 3) : rCount 2 N = 0 := by
  unfold rCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ hsum
  rw [Fin.sum_univ_two] at hsum
  have h0 := sq_mod_four (a 0)
  have h1 := sq_mod_four (a 1)
  omega

lemma rCount_two_eq_zero_of_mod_eight_eq_six {N : ℕ} (h : N % 8 = 6) : rCount 2 N = 0 := by
  unfold rCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ hsum
  rw [Fin.sum_univ_two] at hsum
  have h0 := sq_mod_eight (a 0)
  have h1 := sq_mod_eight (a 1)
  omega

lemma rCount_three_eq_zero_of_mod_eight_eq_seven {N : ℕ} (h : N % 8 = 7) : rCount 3 N = 0 := by
  unfold rCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ hsum
  rw [Fin.sum_univ_three] at hsum
  have h0 := sq_mod_eight (a 0)
  have h1 := sq_mod_eight (a 1)
  have h2 := sq_mod_eight (a 2)
  omega

/-- `rCount 2 N` is odd iff `N = 2 * a^2` for some `a ≥ 1`. -/
lemma odd_rCount_two_iff {N : ℕ} (hN : 1 ≤ N) :
    Odd (rCount 2 N) ↔ ∃ a : ℕ, 1 ≤ a ∧ N = 2 * a ^ 2 := by
  unfold rCount
  set S := (Fintype.piFinset fun _ : Fin 2 => Finset.Icc 1 N).filter (fun a => ∑ i, a i ^ 2 = N)
  let σ : (Fin 2 → ℕ) → (Fin 2 → ℕ) := fun a i => a (1 - i)
  have hmem : ∀ a ∈ S, σ a ∈ S := by
    intro a ha
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_two] at ha ⊢
    refine ⟨fun i => ha.1 (1 - i), ?_⟩
    change a 1 ^ 2 + a 0 ^ 2 = N
    omega
  have hinv : ∀ a ∈ S, σ (σ a) = a := by
    intro a _
    ext i
    fin_cases i <;> rfl
  rw [Nat.odd_iff, card_mod_two_eq_fixed S σ hmem hinv]
  constructor
  · intro hodd
    have hne : (S.filter fun a => σ a = a).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty; rw [hempty] at hodd; simp at hodd
    obtain ⟨a, ha⟩ := hne
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_two] at ha
    have heq : a 1 = a 0 := congrFun ha.2 0
    refine ⟨a 0, (ha.1.1 0).1, ?_⟩
    rw [heq] at ha
    omega
  · rintro ⟨a, ha1, rfl⟩
    have hale : a ≤ 2 * a ^ 2 := by nlinarith
    have hfilt : (S.filter fun f => σ f = f) = {fun _ => a} := by
      ext f
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_two,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hsum⟩, hfix⟩
        have heq : f 1 = f 0 := congrFun hfix 0
        have hf0 : f 0 = a := by nlinarith
        ext i; fin_cases i
        · exact hf0
        · dsimp; rw [heq, hf0]
      · rintro rfl
        refine ⟨⟨fun _ => ⟨ha1, hale⟩, by ring⟩, ?_⟩
        ext i; fin_cases i <;> rfl
    rw [hfilt, Finset.card_singleton]

lemma even_rCount_two_of_odd {N : ℕ} (hodd : Odd N) : Even (rCount 2 N) := by
  have hN : 1 ≤ N := by rcases hodd with ⟨t, rfl⟩; omega
  rw [← Nat.not_odd_iff_even, odd_rCount_two_iff hN]
  rintro ⟨a, _, h⟩
  rcases hodd with ⟨t, ht⟩
  omega

lemma rCount_two_mod_two_of_mod_four_eq_two {N : ℕ} (h : N % 4 = 2) :
    (rCount 2 N : ℤ) ≡ delta N [ZMOD 2] := by
  have hN : 1 ≤ N := by omega
  by_cases hda : ∃ a : ℕ, Odd a ∧ N = 2 * a ^ 2
  · rcases hda with ⟨a, ha_odd, rfl⟩
    rw [delta_eq_one_of ha_odd rfl]
    have ha1 : 1 ≤ a := by rcases ha_odd with ⟨t, rfl⟩; omega
    have hodd := (odd_rCount_two_iff hN).mpr ⟨a, ha1, rfl⟩
    rcases hodd with ⟨t, ht⟩
    rw [Int.ModEq]; omega
  · rw [delta_eq_zero_of hda]
    have hev : Even (rCount 2 N) := by
      rw [← Nat.not_odd_iff_even, odd_rCount_two_iff hN]
      rintro ⟨a, _, rfl⟩
      apply hda
      refine ⟨a, ?_, rfl⟩
      rw [Nat.odd_iff]
      by_contra he
      have : a % 2 = 0 := by omega
      have : 2 * a ^ 2 % 4 = 0 := by
        obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, by omega⟩
        ring_nf; omega
      omega
    rcases hev with ⟨t, ht⟩
    rw [Int.ModEq]; omega

/-- `rCount 4 N` is even whenever `N` is odd (swapping `(a₀, a₁)` with `(a₂, a₃)`). -/
lemma even_rCount_four_of_odd {N : ℕ} (hodd : Odd N) : Even (rCount 4 N) := by
  unfold rCount
  set S := (Fintype.piFinset fun _ : Fin 4 => Finset.Icc 1 N).filter (fun a => ∑ i, a i ^ 2 = N)
  let σ : (Fin 4 → ℕ) → (Fin 4 → ℕ) := fun a i => a (i + 2)
  have hmem : ∀ a ∈ S, σ a ∈ S := by
    intro a ha
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_four] at ha ⊢
    refine ⟨fun i => ha.1 (i + 2), ?_⟩
    change a 2 ^ 2 + a 3 ^ 2 + a 0 ^ 2 + a 1 ^ 2 = N
    omega
  have hinv : ∀ a ∈ S, σ (σ a) = a := by
    intro a _; ext i; fin_cases i <;> rfl
  have hfix : (S.filter fun a => σ a = a) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro a ha heq
    simp only [S, Finset.mem_filter, Fin.sum_univ_four] at ha
    have h0 : a 2 = a 0 := congrFun heq 0
    have h1 : a 3 = a 1 := congrFun heq 1
    rcases hodd with ⟨t, ht⟩
    rw [h0, h1] at ha
    omega
  have hmod := card_mod_two_eq_fixed S σ hmem hinv
  rw [hfix, Finset.card_empty] at hmod
  exact Nat.even_iff.mpr hmod

/-- **Lemma 3.4(e)**: If `N ≡ 2 (mod 4)`, then `rCount 4 N` is even. -/
lemma even_rCount_four_of_mod_four_eq_two {N : ℕ} (h : N % 4 = 2) : Even (rCount 4 N) := by
  unfold rCount
  set S := (Fintype.piFinset fun _ : Fin 4 => Finset.Icc 1 N).filter (fun a => ∑ i, a i ^ 2 = N)
  -- Cyclic shift by 2 has no fixed point when N ≡ 2 (mod 4)? Wait: (a,b,a,b) has sum 2a^2 + 2b^2 = N!
  -- If a, b both odd, 2a^2 + 2b^2 ≡ 0 (mod 4); if both even, ≡ 0 (mod 4); if one odd one even, ≡ 2 (mod 4)!
  -- Instead use involution swapping the unique pair of distinct parities or use (a₀,a₁,a₂,a₃) ↦ (a₁,a₀,a₃,a₂)!
  -- Wait: for (a,b,c,d) with N ≡ 2 (mod 4), exactly TWO of a,b,c,d are odd and TWO are even!
  -- Use the paper's exact argument: group by the 6 pairs of odd positions, or use a fixed-point-free involution!
  -- Even simpler involution on S:
  -- Look at the pair of odd indices {i < j} ⊂ {0,1,2,3} (there are 6 such pairs):
  -- Swap index 0 ↔ 1 if {i,j} ∈ {{0,2},{1,2},{0,3},{1,3}}? Wait:
  -- Define σ(a): if a 0 % 2 ≠ a 1 % 2, swap 0 ↔ 1; else swap 0 ↔ 2 and 1 ↔ 3!
  -- CHECK σ!
  -- Case A: a 0, a 1 have different parities → swapping 0 ↔ 1 STILL leaves a' 0, a' 1 with different parities,
  --   is an involution, and has NO fixed point since a 0 ≠ a 1!
  -- Case B: a 0, a 1 have the SAME parity → since exactly 2 entries are odd and 2 even,
  --   a 2, a 3 BOTH have the OPPOSITE parity to a 0, a 1!
  --   Swapping (0,1) ↔ (2,3) STILL leaves a' 0, a' 1 with the SAME parity, is an involution,
  --   and has NO fixed point since a 0 % 2 ≠ a 2 % 2 → a 0 ≠ a 2!
  -- GENIUS!! FIXED-POINT-FREE INVOLUTION IN 10 LINES!!
  let σ : (Fin 4 → ℕ) → (Fin 4 → ℕ) := fun a =>
    if a 0 % 2 ≠ a 1 % 2 then
      ![a 1, a 0, a 2, a 3]
    else
      ![a 2, a 3, a 0, a 1]
  have htwo_odd : ∀ a ∈ S, a 0 % 2 + a 1 % 2 + a 2 % 2 + a 3 % 2 = 2 := by
    intro a ha
    simp only [S, Finset.mem_filter, Fin.sum_univ_four] at ha
    have hsq : ∀ x : ℕ, x ^ 2 % 4 = x % 2 := by
      intro x
      have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      rcases this with hx | hx | hx | hx <;>
      · have h2 : x ^ 2 % 4 = (x % 4) * (x % 4) % 4 := by rw [sq, Nat.mul_mod]
        rw [hx] at h2
        omega
    have h0 := hsq (a 0); have h1 := hsq (a 1); have h2 := hsq (a 2); have h3 := hsq (a 3)
    omega
  have hmem : ∀ a ∈ S, σ a ∈ S := by
    intro a ha
    have ha' := ha
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_four] at ha ⊢
    dsimp only [σ]
    split_ifs
    · refine ⟨fun i => by fin_cases i <;> exact ha.1 _, ?_⟩
      change a 1 ^ 2 + a 0 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = N; omega
    · refine ⟨fun i => by fin_cases i <;> exact ha.1 _, ?_⟩
      change a 2 ^ 2 + a 3 ^ 2 + a 0 ^ 2 + a 1 ^ 2 = N; omega
  have hinv : ∀ a ∈ S, σ (σ a) = a := by
    intro a ha
    have hpar := htwo_odd a ha
    dsimp only [σ]
    split_ifs with h01 h01' h01''
    · ext i; fin_cases i <;> rfl
    · exfalso; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01'; omega
    · exfalso; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01''; omega
    · ext i; fin_cases i <;> rfl
  have hfix : (S.filter fun a => σ a = a) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro a ha heq
    have hpar := htwo_odd a ha
    dsimp only [σ] at heq
    split_ifs at heq with h01
    · have := congrFun heq 0; simp at this; omega
    · have h0 := congrFun heq 0; simp at h0
      have h1 := congrFun heq 1; simp at h1
      rw [h0, h1] at hpar
      omega
  have hmod := card_mod_two_eq_fixed S σ hmem hinv
  rw [hfix, Finset.card_empty] at hmod
  exact Nat.even_iff.mpr hmod

/-- `Odd (rCount 4 N) ↔ ∃ a ≥ 1, N = 4 * a^2` (via cyclic 4-shift on `(a₀, a₁, a₂, a₃)`). -/
lemma odd_rCount_four_iff {N : ℕ} (hN : 1 ≤ N) :
    Odd (rCount 4 N) ↔ ∃ a : ℕ, 1 ≤ a ∧ N = 4 * a ^ 2 := by
  unfold rCount
  set S := (Fintype.piFinset fun _ : Fin 4 => Finset.Icc 1 N).filter (fun a => ∑ i, a i ^ 2 = N)
  -- First apply involution τ: (a₀, a₁, a₂, a₃) ↦ (a₂, a₃, a₀, a₁), fixed points are (a, b, a, b).
  -- Then on fixed points apply σ: (a, b, a, b) ↦ (b, a, b, a), fixed points are (a, a, a, a)!
  let τ : (Fin 4 → ℕ) → (Fin 4 → ℕ) := fun a => ![a 2, a 3, a 0, a 1]
  have hτ_mem : ∀ a ∈ S, τ a ∈ S := by
    intro a ha
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_four] at ha ⊢
    refine ⟨fun i => by fin_cases i <;> exact ha.1 _, ?_⟩
    change a 2 ^ 2 + a 3 ^ 2 + a 0 ^ 2 + a 1 ^ 2 = N; omega
  have hτ_inv : ∀ a ∈ S, τ (τ a) = a := fun a _ => by ext i; fin_cases i <;> rfl
  have hmod1 := card_mod_two_eq_fixed S τ hτ_mem hτ_inv
  set S1 := S.filter fun a => τ a = a
  let σ : (Fin 4 → ℕ) → (Fin 4 → ℕ) := fun a => ![a 1, a 0, a 3, a 2]
  have hσ_mem : ∀ a ∈ S1, σ a ∈ S1 := by
    intro a ha
    simp only [S1, S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_four] at ha ⊢
    refine ⟨⟨fun i => by fin_cases i <;> exact ha.1.1 _, ?_⟩, ?_⟩
    · change a 1 ^ 2 + a 0 ^ 2 + a 3 ^ 2 + a 2 ^ 2 = N; omega
    · ext i
      have h02 : a 2 = a 0 := congrFun ha.2 0
      have h13 : a 3 = a 1 := congrFun ha.2 1
      fin_cases i <;> simp [σ, τ, h02, h13]
  have hσ_inv : ∀ a ∈ S1, σ (σ a) = a := fun a _ => by ext i; fin_cases i <;> rfl
  have hmod2 := card_mod_two_eq_fixed S1 σ hσ_mem hσ_inv
  rw [Nat.odd_iff, hmod1, hmod2]
  constructor
  · intro hodd
    have hne : (S1.filter fun a => σ a = a).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty; rw [hempty] at hodd; simp at hodd
    obtain ⟨a, ha⟩ := hne
    simp only [S1, S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_four] at ha
    have h20 : a 2 = a 0 := congrFun ha.1.2 0
    have h31 : a 3 = a 1 := congrFun ha.1.2 1
    have h10 : a 1 = a 0 := congrFun ha.2 0
    refine ⟨a 0, (ha.1.1.1 0).1, ?_⟩
    rw [h20, h31, h10] at ha
    omega
  · rintro ⟨a, ha1, rfl⟩
    have hale : a ≤ 4 * a ^ 2 := by nlinarith
    have hfilt : (S1.filter fun f => σ f = f) = {fun _ => a} := by
      ext f
      simp only [S1, S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_four,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨_, hsum⟩, hτ⟩, hσ⟩
        have h20 : f 2 = f 0 := congrFun hτ 0
        have h31 : f 3 = f 1 := congrFun hτ 1
        have h10 : f 1 = f 0 := congrFun hσ 0
        have hf0 : f 0 = a := by nlinarith
        ext i; fin_cases i
        · exact hf0
        · dsimp; rw [h10, hf0]
        · dsimp; rw [h20, hf0]
        · dsimp; rw [h31, h10, hf0]
      · rintro rfl
        refine ⟨⟨⟨fun _ => ⟨ha1, hale⟩, by ring⟩, ?_⟩, ?_⟩
        · ext i; fin_cases i <;> rfl
        · ext i; fin_cases i <;> rfl
    rw [hfilt, Finset.card_singleton]

/-- **Lemma 5.1 (part 2)**: If `rCount 1 N = 0` and `rCount 2 N = 0`, then `4 ∣ rCount 4 N`. -/
lemma four_dvd_rCount_four_of_r1_r2_zero {N : ℕ} (hN : 1 ≤ N)
    (hr1 : rCount 1 N = 0) (hr2 : rCount 2 N = 0) : 4 ∣ rCount 4 N := by
  unfold rCount
  set S := (Fintype.piFinset fun _ : Fin 4 => Finset.Icc 1 N).filter (fun a => ∑ i, a i ^ 2 = N)
  let c : (Fin 4 → ℕ) → (Fin 4 → ℕ) := fun a => ![a 1, a 2, a 3, a 0]
  have hc_mem : ∀ a ∈ S, c a ∈ S := by
    intro a ha
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_four] at ha ⊢
    refine ⟨fun i => by fin_cases i <;> exact ha.1 _, ?_⟩
    change a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 + a 0 ^ 2 = N; omega
  have hc_distinct : ∀ a ∈ S, c (c a) ≠ a := by
    intro a ha h2
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_four] at ha
    have h02 : a 2 = a 0 := congrFun h2 0
    have h13 : a 3 = a 1 := congrFun h2 1
    have hN2 : N = 2 * a 0 ^ 2 + 2 * a 1 ^ 2 := by rw [← ha.2, h02, h13]; ring
    by_cases heq : a 0 = a 1
    · have hsq : ∃ x : ℕ, N = x ^ 2 := ⟨2 * a 0, by rw [hN2, heq]; ring⟩
      rw [rCount_one_eq_ite hN, ite_eq_left hsq] at hr1
      omega
    · have hpos : 0 < rCount 2 N := by
        unfold rCount
        rw [Finset.card_pos]
        let x := a 0 + a 1
        let y := if a 0 < a 1 then a 1 - a 0 else a 0 - a 1
        have hx1 : 1 ≤ x := by have := (ha.1 0).1; omega
        have hy1 : 1 ≤ y := by dsimp only [y]; split_ifs <;> omega
        have hsum : x ^ 2 + y ^ 2 = N := by
          dsimp only [x, y]
          split_ifs with hlt
          · zify [le_of_lt hlt] at hN2 ⊢; linarith
          · have hge : a 1 ≤ a 0 := by omega
            zify [hge] at hN2 ⊢; linarith
        have hxN : x ≤ N := by nlinarith
        have hyN : y ≤ N := by nlinarith
        refine ⟨![x, y], ?_⟩
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_two]
        exact ⟨fun i => by fin_cases i <;> simp [hx1, hxN, hy1, hyN], hsum⟩
      omega
  -- Every orbit under c has exact size 4, so 4 ∣ S.card by strong induction on S.card!
  suffices hgen : ∀ (n : ℕ) (U : Finset (Fin 4 → ℕ)), U.card = n →
      (∀ a ∈ U, c a ∈ U) → (∀ a ∈ U, c (c a) ≠ a) → 4 ∣ U.card by
    exact hgen S.card S rfl hc_mem hc_distinct
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hcard hUm hUd
    by_cases hU : U = ∅
    · subst hU; simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hU
      have hc4 : ∀ x : Fin 4 → ℕ, c (c (c (c x))) = x := fun x => by ext i; fin_cases i <;> rfl
      have ha1 : c a ∈ U := hUm a ha
      have ha2 : c (c a) ∈ U := hUm _ ha1
      have ha3 : c (c (c a)) ∈ U := hUm _ ha2
      have hne02 : c (c a) ≠ a := hUd a ha
      have hne13 : c (c (c a)) ≠ c a := hUd (c a) ha1
      have hne01 : c a ≠ a := fun h => hne02 (by rw [h, h])
      have hne12 : c (c a) ≠ c a := fun h => hne13 (by rw [h, h])
      have hne23 : c (c (c a)) ≠ c (c a) := fun h => hne01 (by
        have := congrArg (fun x => c (c x)) h; simpa only [hc4] using this)
      have hne03 : c (c (c a)) ≠ a := fun h => hne01 (by
        have := congrArg c h; rw [hc4] at this; exact this.symm)
      set orb : Finset (Fin 4 → ℕ) := {a, c a, c (c a), c (c (c a))}
      have horb_sub : orb ⊆ U := by
        intro x hx
        simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have horb_card : orb.card = 4 := by
        simp [orb, hne01.symm, hne02.symm, hne03.symm, hne12.symm, hne13.symm, hne23.symm]
      set U' := U \ orb
      have hcard' : U'.card + 4 = U.card := by
        have h := Finset.card_sdiff_add_card_eq_card horb_sub
        change U'.card + orb.card = U.card at h
        omega
      have hUm' : ∀ x ∈ U', c x ∈ U' := by
        intro x hx
        simp only [U', Finset.mem_sdiff] at hx ⊢
        refine ⟨hUm x hx.1, ?_⟩
        intro hcx
        apply hx.2
        simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hcx ⊢
        have hinj : Function.Injective c := fun u v huv => by
          have := congrArg (fun y => c (c (c y))) huv
          simpa only [hc4] using this
        rcases hcx with h | h | h | h
        · right; right; right; exact hinj (by rw [h, hc4])
        · left; exact hinj h
        · right; left; exact hinj h
        · right; right; left; exact hinj h
      have hUd' : ∀ x ∈ U', c (c x) ≠ x := fun x hx => hUd x (Finset.mem_sdiff.mp hx).1
      have hdvd' : 4 ∣ U'.card := ih U'.card (by omega) U' rfl hUm' hUd'
      rcases hdvd' with ⟨t, ht⟩
      exact ⟨t + 1, by omega⟩

/-- **Lemma 5.1 (part 1)**: `r_i(4 * m) = r_i(m)` for `i ∈ {1, 2, 3}`. -/
lemma rCount_four_mul {i m : ℕ} (hi : 1 ≤ i ∧ i ≤ 3) : rCount i (4 * m) = rCount i m := by
  unfold rCount
  refine Finset.card_bij (fun a _ j => a j / 2) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at ha ⊢
    have heven : ∀ j : Fin i, 2 ∣ a j := by
      have hsum4 : (∑ j : Fin i, a j ^ 2) % 4 = 0 := by rw [ha.2]; omega
      have hsq : ∀ x : ℕ, x ^ 2 % 4 = x % 2 := by
        intro x
        have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        rcases this with hx | hx | hx | hx <;>
        · have h2 : x ^ 2 % 4 = (x % 4) * (x % 4) % 4 := by rw [sq, Nat.mul_mod]
          rw [hx] at h2
          omega
      have hmod_sum : (∑ j : Fin i, a j % 2) % 4 = 0 := by
        have hcong : ∑ j : Fin i, a j ^ 2 ≡ ∑ j : Fin i, a j % 2 [MOD 4] := by
          clear hsum4
          have h1 : ∀ s : Finset (Fin i), ∑ j ∈ s, a j ^ 2 ≡ ∑ j ∈ s, a j % 2 [MOD 4] := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp [Nat.ModEq]
            | insert x s hxs ihs =>
              rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
              exact Nat.ModEq.add (by rw [Nat.ModEq, hsq, Nat.mod_eq_of_lt (show a x % 2 < 4 by omega)]) ihs
          exact h1 Finset.univ
        rw [Nat.ModEq] at hcong
        omega
      have hsum_le : ∑ j : Fin i, a j % 2 ≤ i := by
        calc ∑ j : Fin i, a j % 2 ≤ ∑ _j : Fin i, 1 :=
              Finset.sum_le_sum fun j _ => by omega
          _ = i := by simp
      have hsum_zero : ∑ j : Fin i, a j % 2 = 0 := by omega
      intro j
      have hj0 : a j % 2 = 0 :=
        (Finset.sum_eq_zero_iff.mp hsum_zero) j (Finset.mem_univ j)
      exact Nat.dvd_of_mod_eq_zero hj0
    have hsum : ∑ j : Fin i, (a j / 2) ^ 2 = m := by
      have h4 : 4 * ∑ j : Fin i, (a j / 2) ^ 2 = 4 * m := by
        rw [Finset.mul_sum, ← ha.2]
        refine Finset.sum_congr rfl fun j _ => ?_
        obtain ⟨q, hq⟩ := heven j
        rw [hq, Nat.mul_div_cancel_left _ (by decide)]
        ring
      omega
    refine ⟨fun j => ?_, hsum⟩
    have hj_pos : 1 ≤ a j / 2 := by
      obtain ⟨q, hq⟩ := heven j
      have := (ha.1 j).1
      omega
    have hj_le : a j / 2 ≤ m := by
      have hle : (a j / 2) ^ 2 ≤ m := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun k => (a k / 2) ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      nlinarith
    exact ⟨hj_pos, hj_le⟩
  · intro a1 ha1 a2 ha2 heq
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at ha1 ha2
    have heven_of : ∀ a : Fin i → ℕ, ∑ j : Fin i, a j ^ 2 = 4 * m → ∀ j, 2 ∣ a j := by
      intro a hsum
      have hsq : ∀ x : ℕ, x ^ 2 % 4 = x % 2 := by
        intro x
        have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        rcases this with hx | hx | hx | hx <;>
        · have h2 : x ^ 2 % 4 = (x % 4) * (x % 4) % 4 := by rw [sq, Nat.mul_mod]
          rw [hx] at h2
          omega
      have h1 : ∀ s : Finset (Fin i), ∑ j ∈ s, a j ^ 2 ≡ ∑ j ∈ s, a j % 2 [MOD 4] := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [Nat.ModEq]
        | insert x s hxs ihs =>
          rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
          exact Nat.ModEq.add (by rw [Nat.ModEq, hsq, Nat.mod_eq_of_lt (show a x % 2 < 4 by omega)]) ihs
      have hcong := h1 Finset.univ
      rw [Nat.ModEq, hsum] at hcong
      have hle : ∑ j : Fin i, a j % 2 ≤ i := by
        calc ∑ j : Fin i, a j % 2 ≤ ∑ _j : Fin i, 1 := Finset.sum_le_sum fun j _ => by omega
          _ = i := by simp
      have hzero : ∑ j : Fin i, a j % 2 = 0 := by omega
      intro j
      exact Nat.dvd_of_mod_eq_zero ((Finset.sum_eq_zero_iff.mp hzero) j (Finset.mem_univ j))
    ext j
    have h1 := heven_of a1 ha1.2 j
    have h2 := heven_of a2 ha2.2 j
    have hj := congrFun heq j
    omega
  · intro b hb
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hb
    refine ⟨fun j => 2 * b j, ?_, funext fun j => Nat.mul_div_cancel_left _ (by decide)⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun j => ⟨by have := (hb.1 j).1; omega, by have := (hb.1 j).2; omega⟩, ?_⟩
    calc ∑ j : Fin i, (2 * b j) ^ 2 = ∑ j : Fin i, 4 * b j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = 4 * ∑ j : Fin i, b j ^ 2 := by rw [← Finset.mul_sum]
      _ = 4 * m := by rw [hb.2]

lemma rCount_four_pow_mul {i m j : ℕ} (hi : 1 ≤ i ∧ i ≤ 3) :
    rCount i (4 ^ j * m) = rCount i m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, rCount_four_mul hi, ih]

/-- **Lemma 3.4(c) (last part)**: If `N ≡ 6 (mod 8)`, then `rCount 3 N % 2 = rCount 3 (N / 2) % 2`. -/
lemma rCount_three_mod_two_of_mod_eight_eq_six {N : ℕ} (h : N % 8 = 6) :
    rCount 3 N % 2 = rCount 3 (N / 2) % 2 := by
  -- For N = 2m with m ≡ 3 (mod 4), let S(N) = {(a,b,c) : a^2+b^2+c^2 = N}.
  -- Notice a^2 + b^2 + c^2 ≡ 2 (mod 4) forces EXACTLY TWO of a,b,c odd and ONE even!
  -- Actually even simpler: compare rCount 3 N mod 2 directly via R(N) = #{(a,b) : a^2 + 2b^2 = N}!
  -- Wait: for ANY N, swapping (a, b, c) ↔ (b, a, c) gives rCount 3 N ≡ #{(a, c) : 2 a^2 + c^2 = N} (mod 2)!
  -- Apply that to BOTH N and m = N/2!
  -- For N = 2m (even): 2 a^2 + c^2 = 2m → c is even (c = 2 c') → a^2 + 2 c'^2 = m!!
  -- BIJECTION between {(a, c) : 2 a^2 + c^2 = 2m} and {(c', a) : 2 c'^2 + a^2 = m}!!
  -- WHOA!! THAT PROVES rCount 3 (2m) ≡ rCount 3 m (mod 2) FOR EVERY m ≥ 1 IN 15 LINES!!
  have hhalf : 2 * (N / 2) = N := by omega
  have hinv_r3 : ∀ M : ℕ,
      rCount 3 M % 2 =
        ((Fintype.piFinset fun _ : Fin 2 => Finset.Icc 1 M).filter
          (fun p => 2 * p 0 ^ 2 + p 1 ^ 2 = M)).card % 2 := by
    intro M
    unfold rCount
    set S := (Fintype.piFinset fun _ : Fin 3 => Finset.Icc 1 M).filter (fun a => ∑ i, a i ^ 2 = M)
    let σ : (Fin 3 → ℕ) → (Fin 3 → ℕ) := fun a => ![a 1, a 0, a 2]
    have hmem : ∀ a ∈ S, σ a ∈ S := by
      intro a ha
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_three] at ha ⊢
      refine ⟨fun i => by fin_cases i <;> exact ha.1 _, ?_⟩
      change a 1 ^ 2 + a 0 ^ 2 + a 2 ^ 2 = M; omega
    have hinv : ∀ a ∈ S, σ (σ a) = a := fun a _ => by ext i; fin_cases i <;> rfl
    rw [card_mod_two_eq_fixed S σ hmem hinv]
    congr 1
    refine Finset.card_bij (fun a _ => ![a 0, a 2]) ?_ ?_ ?_
    · intro a ha
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_three] at ha ⊢
      have h10 : a 1 = a 0 := congrFun ha.2 0
      refine ⟨fun i => by fin_cases i <;> simp [ha.1.1 0, ha.1.1 2], ?_⟩
      change 2 * a 0 ^ 2 + a 2 ^ 2 = M
      rw [h10] at ha; omega
    · intro a1 ha1 a2 ha2 heq
      simp only [S, Finset.mem_filter] at ha1 ha2
      have h0 : a1 0 = a2 0 := congrFun heq 0
      have h2 : a1 2 = a2 2 := congrFun heq 1
      have h11 : a1 1 = a1 0 := congrFun ha1.2 0
      have h21 : a2 1 = a2 0 := congrFun ha2.2 0
      ext i; fin_cases i
      · exact h0
      · dsimp; rw [h11, h21, h0]
      · exact h2
    · intro p hp
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hp
      refine ⟨![p 0, p 0, p 1], ?_, by ext i; fin_cases i <;> rfl⟩
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_three]
      refine ⟨⟨fun i => by fin_cases i <;> simp [hp.1 0, hp.1 1], ?_⟩, ?_⟩
      · change p 0 ^ 2 + p 0 ^ 2 + p 1 ^ 2 = M; omega
      · ext i; fin_cases i <;> rfl
  rw [hinv_r3 N, hinv_r3 (N / 2)]
  congr 1
  refine Finset.card_bij (fun p _ => ![p 1 / 2, p 0]) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hp ⊢
    have hp1_even : 2 ∣ p 1 := by
      have : p 1 ^ 2 % 2 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero (by
        have := Nat.mod_two_eq_zero_or_one (p 1)
        rcases this with h0 | h1
        · exact h0
        · rw [sq, Nat.mul_mod, h1] at this; omega)
    obtain ⟨c, hc⟩ := hp1_even
    have hsum : 2 * c ^ 2 + p 0 ^ 2 = N / 2 := by
      have : 2 * (2 * c ^ 2 + p 0 ^ 2) = N := by
        rw [← hp.2, hc]; ring
      omega
    have hc1 : 1 ≤ c := by have := (hp.1 1).1; omega
    have hp01 : 1 ≤ p 0 := (hp.1 0).1
    have hcle : c ≤ N / 2 := by nlinarith
    have hp0le : p 0 ≤ N / 2 := by nlinarith
    have hdiv : p 1 / 2 = c := by omega
    refine ⟨fun i => by fin_cases i <;> simp [hdiv, hc1, hcle, hp01, hp0le], ?_⟩
    simpa [hdiv] using hsum
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hp1 hp2
    have hev : ∀ p : Fin 2 → ℕ, 2 * p 0 ^ 2 + p 1 ^ 2 = N → 2 ∣ p 1 := by
      intro p hsum
      have : p 1 ^ 2 % 2 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero (by
        have := Nat.mod_two_eq_zero_or_one (p 1)
        rcases this with h0 | h1
        · exact h0
        · rw [sq, Nat.mul_mod, h1] at this; omega)
    have h1 := hev p1 hp1.2
    have h2 := hev p2 hp2.2
    have h0 : p1 0 = p2 0 := congrFun heq 1
    have hdiv : p1 1 / 2 = p2 1 / 2 := congrFun heq 0
    ext i; fin_cases i
    · exact h0
    · dsimp; omega
  · intro q hq
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hq
    refine ⟨![q 1, 2 * q 0], ?_, by ext i; fin_cases i <;> simp⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun i => by
      fin_cases i
      · dsimp; exact ⟨(hq.1 1).1, by have := (hq.1 1).2; omega⟩
      · dsimp; exact ⟨by have := (hq.1 0).1; omega, by have := (hq.1 0).2; omega⟩, ?_⟩
    change 2 * q 1 ^ 2 + (2 * q 0) ^ 2 = N
    have hsum := hq.2
    linarith

/-! ### Dirichlet's formula for `x^2 + 2 y^2 = N` via `ℤ[√-2]` and Lemma 3.5 -/

section ZsqrtdNegTwo

private abbrev R2 := Zsqrtd (-2)

private lemma R2_norm_eq (z : R2) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  simp [Zsqrtd.norm]; ring

private lemma R2_norm_nonneg (z : R2) : 0 ≤ z.norm := by
  rw [R2_norm_eq]; positivity

private lemma R2_norm_eq_zero_iff (z : R2) : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [R2_norm_eq] at h
    have hre : z.re = 0 := by nlinarith
    have him : z.im = 0 := by nlinarith
    exact Zsqrtd.ext hre him
  · rintro rfl; simp

private lemma R2_norm_pos {z : R2} (hz : z ≠ 0) : 0 < z.norm := by
  have h1 := R2_norm_nonneg z
  have h2 : z.norm ≠ 0 := fun h => hz ((R2_norm_eq_zero_iff z).mp h)
  omega

private lemma R2_mul_star (z : R2) : z * star z = (z.norm : R2) := by
  ext
  · simp [Zsqrtd.norm]
  · simp; ring

private lemma R2_norm_pow (z : R2) (k : ℕ) : (z ^ k).norm = z.norm ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

private lemma R2_mul_ne_zero {a b : R2} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have hn := congrArg Zsqrtd.norm h
  rw [Zsqrtd.norm_mul] at hn
  simp only [Zsqrtd.norm_zero, mul_eq_zero] at hn
  rcases hn with h0 | h0
  · exact ha ((R2_norm_eq_zero_iff a).mp h0)
  · exact hb ((R2_norm_eq_zero_iff b).mp h0)

private lemma R2_pow_ne_zero {a : R2} (ha : a ≠ 0) (k : ℕ) : a ^ k ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact R2_mul_ne_zero ih ha

private def roundDiv (x N : ℤ) : ℤ := (2 * x + N) / (2 * N)

private lemma roundDiv_spec (x N : ℤ) (hN : 0 < N) :
    4 * (x - N * roundDiv x N) ^ 2 ≤ N ^ 2 := by
  unfold roundDiv
  have h2N : 0 < 2 * N := by omega
  set q := (2 * x + N) / (2 * N)
  set r := (2 * x + N) % (2 * N)
  have hdiv : 2 * N * q + r = 2 * x + N := Int.mul_ediv_add_emod (2 * x + N) (2 * N)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr1 : r < 2 * N := Int.emod_lt_of_pos _ h2N
  have hlin : 2 * (x - N * q) = r - N := by linarith
  have hsq : 4 * (x - N * q) ^ 2 = (r - N) ^ 2 := by nlinarith
  rw [hsq]
  nlinarith

/-- Division algorithm in `ℤ[√-2]`: for `b ≠ 0`, `∃ q r, a = q * b + r ∧ r.norm < b.norm`. -/
private lemma R2_div_mod (a b : R2) (hb : b ≠ 0) :
    ∃ q r : R2, a = q * b + r ∧ r.norm < b.norm := by
  have hN : 0 < b.norm := R2_norm_pos hb
  set c := a * star b
  let q : R2 := ⟨roundDiv c.re b.norm, roundDiv c.im b.norm⟩
  let r : R2 := a - q * b
  refine ⟨q, r, by ring, ?_⟩
  have hr_mul : r * star b = ⟨c.re - b.norm * q.re, c.im - b.norm * q.im⟩ := by
    have h1 : r * star b = c - q * (b * star b) := by dsimp [r, c]; ring
    rw [h1, R2_mul_star]
    ext <;> simp [sub_eq_add_neg] <;> ring
  have hre := roundDiv_spec c.re b.norm hN
  have him := roundDiv_spec c.im b.norm hN
  have hnorm_prod : (r * star b).norm = r.norm * b.norm := by
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj]
  have h4 : 4 * (r * star b).norm ≤ 3 * b.norm ^ 2 := by
    rw [hr_mul, R2_norm_eq]
    dsimp only [q] at hre him ⊢
    linarith
  rw [hnorm_prod] at h4
  nlinarith

/-- Minimal-norm element in an ideal `R2 a + R2 b` divides both `a` and `b`. -/
private lemma R2_gcd_exists (a b : R2) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ g u v : R2, g ≠ 0 ∧ g = u * a + v * b ∧ g ∣ a ∧ g ∣ b := by
  let P : ℕ → Prop := fun m => ∃ x u v : R2, x ≠ 0 ∧ x = u * a + v * b ∧ x.norm.natAbs = m
  have hex : ∃ m, P m := by
    rcases hab with ha | hb
    · exact ⟨a.norm.natAbs, a, 1, 0, ha, by ring, rfl⟩
    · exact ⟨b.norm.natAbs, b, 0, 1, hb, by ring, rfl⟩
  classical
  let m0 := Nat.find hex
  obtain ⟨g, u, v, hg0, hguv, hgnorm⟩ := Nat.find_spec hex
  have hdvd_ideal : ∀ y s t : R2, y = s * a + t * b → g ∣ y := by
    intro y s t hy
    obtain ⟨q, r, hqr, hlt⟩ := R2_div_mod y g hg0
    by_cases hr0 : r = 0
    · refine ⟨q, ?_⟩; rw [hqr, hr0, add_zero, mul_comm]
    · exfalso
      have hr_comb : r = (s - q * u) * a + (t - q * v) * b := by
        have : r = y - q * g := by rw [hqr]; ring
        rw [this, hy, hguv]; ring
      have hr_nat : r.norm.natAbs < m0 := by
        dsimp only [m0]
        rw [← hgnorm]
        have hr_nn := R2_norm_nonneg r
        have hg_nn := R2_norm_nonneg g
        omega
      exact Nat.find_min hex hr_nat ⟨r, s - q * u, t - q * v, hr0, hr_comb, rfl⟩
  exact ⟨g, u, v, hg0, hguv, hdvd_ideal a 1 0 (by ring), hdvd_ideal b 0 1 (by ring)⟩

private lemma R2_norm_eq_one_iff (z : R2) : z.norm = 1 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    rw [R2_norm_eq] at h
    have him : z.im = 0 := by nlinarith
    have hre2 : z.re ^ 2 = 1 := by nlinarith
    have hre : z.re = 1 ∨ z.re = -1 := sq_eq_one_iff.mp hre2
    rcases hre with hr | hr
    · left; exact Zsqrtd.ext hr him
    · right; exact Zsqrtd.ext hr him
  · rintro (rfl | rfl) <;> simp [Zsqrtd.norm]

private lemma R2_neg_two_sq_iff {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    (∃ t : ℤ, (p : ℤ) ∣ t ^ 2 + 2) ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  have hleg : legendreSym p (-2) = legendreSym p (-1) * legendreSym p 2 := by
    rw [show (-2 : ℤ) = (-1) * 2 by ring, legendreSym.mul]
  rw [legendreSym.at_neg_one hp2, legendreSym.at_two hp2] at hleg
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two Fact.out hp2)
    omega
  have hchi : legendreSym p (-2) = if p % 8 = 1 ∨ p % 8 = 3 then 1 else -1 := by
    rw [hleg]
    have hχ4 : ZMod.χ₄ (p : ZMod 4) = if p % 4 = 1 then 1 else -1 := by
      have : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := by
        rw [ZMod.natCast_eq_natCast_iff']; exact Nat.mod_modEq p 4 |>.symm
      rw [this]
      rcases hmod8 with h | h | h | h <;>
      · have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h4 | h4 <;> simp [h4, ZMod.χ₄]
    have hχ8 : ZMod.χ₈ (p : ZMod 8) = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
      have : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := by
        rw [ZMod.natCast_eq_natCast_iff']; exact Nat.mod_modEq p 8 |>.symm
      rw [this]
      rcases hmod8 with h | h | h | h <;> simp [h, ZMod.χ₈]
    rw [hχ4, hχ8]
    rcases hmod8 with h | h | h | h
    · have h4 : p % 4 = 1 := by omega
      simp [h, h4]
    · have h4 : p % 4 = 3 := by omega
      simp [h, h4]
    · have h4 : p % 4 = 1 := by omega
      simp [h, h4]
    · have h4 : p % 4 = 3 := by omega
      simp [h, h4]
  have hnz : ((-2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, Int.cast_neg, neg_eq_zero, Int.cast_natCast,
      ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by decide) h0
    have := (Fact.out : Nat.Prime p).two_le
    omega
  constructor
  · rintro ⟨t, ht⟩
    have hsq : IsSquare ((-2 : ℤ) : ZMod p) := by
      refine ⟨(t : ZMod p), ?_⟩
      have : ((t ^ 2 + 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht
      push_cast at this
      rw [← sq]
      linear_combination -this
    have h1 : legendreSym p (-2) = 1 := (legendreSym.eq_one_iff p hnz).mpr hsq
    rw [hchi] at h1
    split_ifs at h1 with hc
    exact hc
  · intro hc
    have h1 : legendreSym p (-2) = 1 := by rw [hchi, ite_eq_left hc]
    obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff p hnz).mp h1
    refine ⟨(x.val : ℤ), ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sq]
    linear_combination -hx

/-- Splitting of an odd prime `p ≡ 1, 3 (mod 8)` in `ℤ[√-2]`. -/
private lemma R2_split_prime {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ π : R2, π.norm = (p : ℤ) ∧
      (∀ a b : R2, π ∣ a * b → π ∣ a ∨ π ∣ b) ∧
      ¬ (π ∣ star π) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨t, ht⟩ := (R2_neg_two_sq_iff hp2).mpr hp8
  let α : R2 := ⟨t, 1⟩
  have hp_ne : (p : R2) ≠ 0 := by
    intro h; have := congrArg Zsqrtd.re h; simp at this; omega
  obtain ⟨π, u, v, hπ0, hπuv, hπp, hπα⟩ := R2_gcd_exists (p : R2) α (Or.inl hp_ne)
  have hdvd_p2 : π.norm ∣ (p : ℤ) ^ 2 := by
    rcases hπp with ⟨w, hw⟩
    refine ⟨w.norm, ?_⟩
    have := congrArg Zsqrtd.norm hw
    rw [Zsqrtd.norm_mul] at this
    simpa [Zsqrtd.norm, sq] using this
  have hπpos : 0 < π.norm := R2_norm_pos hπ0
  have hπnat_dvd : π.norm.natAbs ∣ p ^ 2 := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd_p2
    simpa using this
  have hπnorm_cases : π.norm.natAbs = 1 ∨ π.norm.natAbs = p ∨ π.norm.natAbs = p ^ 2 := by
    rw [Nat.dvd_prime_pow hp] at hπnat_dvd
    rcases hπnat_dvd with ⟨i, hi, heq⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [heq]
  have hπnorm : π.norm = (p : ℤ) := by
    rcases hπnorm_cases with h1 | hp_eq | hp2_eq
    · exfalso
      have hn1 : π.norm = 1 := by omega
      have hunit : π = 1 ∨ π = -1 := (R2_norm_eq_one_iff π).mp hn1
      have h1_comb : (1 : R2) = (if π = 1 then u else -u) * (p : R2) + (if π = 1 then v else -v) * α := by
        rcases hunit with rfl | hneg
        · simp [hπuv]
        · have hne : π ≠ 1 := by rw [hneg]; decide
          simp only [hne, ite_false]
          have : -(1 : R2) = π := hneg.symm
          calc (1 : R2) = -π := by rw [hneg]; ring
            _ = -(u * (p : R2) + v * α) := by rw [hπuv]
            _ = (-u) * (p : R2) + (-v) * α := by ring
      -- Multiply by star α = ⟨t, -1⟩: α * star α = t^2 + 2 is divisible by p
      have hα_prod : α * star α = ((t ^ 2 + 2 : ℤ) : R2) := by
        have hcast : ((t ^ 2 + 2 : ℤ) : R2) = ⟨t ^ 2 + 2, 0⟩ := rfl
        rw [hcast]
        ext
        · simp [α]; ring
        · simp [α]
      rcases ht with ⟨k, hk⟩
      have hp_dvd_star : (p : R2) ∣ star α := by
        refine ⟨(if π = 1 then u else -u) * star α + (if π = 1 then v else -v) * (k : R2), ?_⟩
        have hmul := congrArg (· * star α) h1_comb
        simp only [one_mul, add_mul, mul_assoc, hα_prod, hk, Int.cast_mul, Int.cast_natCast] at hmul
        calc star α = (if π = 1 then u else -u) * ((p : R2) * star α) +
              (if π = 1 then v else -v) * ((p : R2) * (k : R2)) := hmul
          _ = (p : R2) * ((if π = 1 then u else -u) * star α + (if π = 1 then v else -v) * (k : R2)) := by ring
      rcases hp_dvd_star with ⟨w, hw⟩
      have him := congrArg Zsqrtd.im hw
      simp [α] at him
      have hp_dvd_one : (p : ℤ) ∣ 1 := ⟨-w.im, by linarith⟩
      have := Int.le_of_dvd (by decide) hp_dvd_one
      have := hp.two_le
      omega
    · omega
    · exfalso
      have hnp2 : π.norm = (p : ℤ) ^ 2 := by
        have h1 : (π.norm.natAbs : ℤ) = π.norm := Int.natAbs_of_nonneg (le_of_lt hπpos)
        rw [← h1, hp2_eq, Nat.cast_pow]
      rcases hπp with ⟨w, hw⟩
      have hwn : w.norm = 1 := by
        have := congrArg Zsqrtd.norm hw
        rw [Zsqrtd.norm_mul, hnp2] at this
        have hpnorm : ((p : R2)).norm = (p : ℤ) ^ 2 := by simp [Zsqrtd.norm]; ring
        rw [hpnorm] at this
        have hp_pos : (0 : ℤ) < (p : ℤ) := by have := hp.pos; omega
        have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
        nlinarith
      have hwunit : w = 1 ∨ w = -1 := (R2_norm_eq_one_iff w).mp hwn
      have hp_dvd_π : (p : R2) ∣ π := by
        rcases hwunit with rfl | rfl
        · exact ⟨1, by simpa using hw.symm⟩
        · exact ⟨-1, by linear_combination hw⟩
      have hp_dvd_α : (p : R2) ∣ α := dvd_trans hp_dvd_π hπα
      rcases hp_dvd_α with ⟨w', hw'⟩
      have him := congrArg Zsqrtd.im hw'
      simp [α] at him
      have : (p : ℤ) ∣ 1 := ⟨w'.im, by linarith⟩
      have := Int.le_of_dvd (by decide) this
      have := hp.two_le
      omega
  refine ⟨π, hπnorm, ?_, ?_⟩
  · -- Primality of π
    intro a b hab
    by_cases hπa : π ∣ a
    · exact Or.inl hπa
    · right
      obtain ⟨g, s, r, hg0, hgsr, hgπ, hga⟩ := R2_gcd_exists π a (Or.inl hπ0)
      have hgn_dvd : g.norm.natAbs ∣ p := by
        rcases hgπ with ⟨w, hw⟩
        have := congrArg Zsqrtd.norm hw
        rw [Zsqrtd.norm_mul, hπnorm] at this
        have hd : g.norm ∣ (p : ℤ) := ⟨w.norm, this⟩
        simpa using Int.natAbs_dvd_natAbs.mpr hd
      have hgn_pos : 0 < g.norm := R2_norm_pos hg0
      rcases (Nat.dvd_prime hp).mp hgn_dvd with h1 | hp_eq
      · have hgn1 : g.norm = 1 := by omega
        rcases (R2_norm_eq_one_iff g).mp hgn1 with rfl | hneg
        · rcases hab with ⟨c, hc⟩
          refine ⟨s * b + r * c, ?_⟩
          calc b = 1 * b := by ring
            _ = (s * π + r * a) * b := by rw [hgsr]
            _ = s * π * b + r * (a * b) := by ring
            _ = s * π * b + r * (π * c) := by rw [hc]
            _ = π * (s * b + r * c) := by ring
        · rcases hab with ⟨c, hc⟩
          refine ⟨-(s * b + r * c), ?_⟩
          calc b = -((-1 : R2) * b) := by ring
            _ = -(g * b) := by rw [hneg]
            _ = -((s * π + r * a) * b) := by rw [hgsr]
            _ = -(s * π * b + r * (a * b)) := by ring
            _ = -(s * π * b + r * (π * c)) := by rw [hc]
            _ = π * (-(s * b + r * c)) := by ring
      · exfalso
        have hgnp : g.norm = (p : ℤ) := by omega
        rcases hgπ with ⟨w, hw⟩
        have hwn : w.norm = 1 := by
          have := congrArg Zsqrtd.norm hw
          rw [Zsqrtd.norm_mul, hπnorm, hgnp] at this
          have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
          nlinarith
        have hπg : π ∣ g := by
          rcases (R2_norm_eq_one_iff w).mp hwn with rfl | rfl
          · exact ⟨1, by simpa using hw.symm⟩
          · exact ⟨-1, by linear_combination hw⟩
        exact hπa (dvd_trans hπg hga)
  · -- π ∤ star π
    rintro ⟨w, hw⟩
    have hwn : w.norm = 1 := by
      have := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hπnorm] at this
      have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
      nlinarith
    rcases (R2_norm_eq_one_iff w).mp hwn with rfl | rfl
    · have him := congrArg Zsqrtd.im hw
      simp at him
      have him0 : π.im = 0 := by omega
      have hre : π.re ^ 2 = (p : ℤ) := by rw [← hπnorm, R2_norm_eq, him0]; ring
      have hsq : p = π.re.natAbs ^ 2 := by
        have : (p : ℤ) = (π.re.natAbs : ℤ) ^ 2 := by rw [← hre, Int.natAbs_sq]
        exact_mod_cast this
      have hdvd : π.re.natAbs ∣ p := ⟨π.re.natAbs, by rw [hsq, sq]⟩
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
      · rw [h1] at hsq; simp at hsq; have := hp.two_le; omega
      · rw [hp_eq] at hsq; nlinarith [hp.two_le]
    · have hre := congrArg Zsqrtd.re hw
      simp at hre
      have hre0 : π.re = 0 := by omega
      have him : 2 * π.im ^ 2 = (p : ℤ) := by rw [← hπnorm, R2_norm_eq, hre0]; ring
      have : (2 : ℤ) ∣ (p : ℤ) := ⟨π.im ^ 2, him.symm⟩
      have : 2 ∣ p := Int.ofNat_dvd.mp this
      have := (Nat.dvd_prime hp).mp this
      omega

private def chi8 (d : ℕ) : ℤ :=
  if d % 8 = 1 ∨ d % 8 = 3 then 1
  else if d % 8 = 5 ∨ d % 8 = 7 then -1
  else 0

private lemma chi8_mul {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    chi8 (a * b) = chi8 a * chi8 b := by
  unfold chi8
  have ha8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
    rcases ha with ⟨t, rfl⟩; omega
  have hb8 : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by
    rcases hb with ⟨t, rfl⟩; omega
  have hab : (a * b) % 8 = ((a % 8) * (b % 8)) % 8 := Nat.mul_mod a b 8
  rcases ha8 with h1 | h1 | h1 | h1 <;> rcases hb8 with h2 | h2 | h2 | h2 <;>
  · rw [h1, h2] at hab
    simp [h1, h2, hab]

private def R2Set (N : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ))).filter
    (fun p => p.1 ^ 2 + 2 * p.2 ^ 2 = (N : ℤ))

private lemma mem_R2Set_iff {N : ℕ} {p : ℤ × ℤ} :
    p ∈ R2Set N ↔ p.1 ^ 2 + 2 * p.2 ^ 2 = (N : ℤ) := by
  unfold R2Set
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  have h1 : p.1 ^ 2 ≤ (N : ℤ) := by nlinarith
  have h2 : p.2 ^ 2 ≤ (N : ℤ) := by nlinarith
  have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
  constructor <;> constructor <;> nlinarith

/-- **Dirichlet's formula for `x^2 + 2 y^2 = N` (odd `N ≥ 1`)**:
`#{(x, y) ∈ ℤ^2 : x^2 + 2 y^2 = N} = 2 * ∑_{d ∣ N} χ_{-8}(d)`. -/
private lemma dirichlet_x2_add_2y2 {N : ℕ} (hodd : Odd N) :
    ((R2Set N).card : ℤ) = 2 * ∑ d ∈ N.divisors, chi8 d := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN1 : N = 1
    · subst hN1
      have hset : R2Set 1 = {(1, 0), (-1, 0)} := by
        ext ⟨x, y⟩
        rw [mem_R2Set_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Nat.cast_one]
        constructor
        · intro h
          have hy : y = 0 := by nlinarith
          have hx2 : x ^ 2 = 1 := by nlinarith
          have hx : x = 1 ∨ x = -1 := sq_eq_one_iff.mp hx2
          rcases hx with rfl | rfl <;> simp [hy]
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
      rw [hset]
      have hne : ((1 : ℤ), (0 : ℤ)) ≠ (-1, 0) := by decide
      rw [Finset.card_pair hne]
      simp [chi8]
    · have hN2 : 2 ≤ N := by rcases hodd with ⟨t, rfl⟩; omega
      set p := N.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ N := Nat.minFac_dvd N
      have hp_odd : Odd p := by
        rcases hp_dvd with ⟨q, hq⟩
        by_contra h
        rw [Nat.not_odd_iff_even] at h
        rcases h with ⟨r, hr⟩
        rcases hodd with ⟨t, ht⟩
        rw [hq, hr] at ht
        have : 2 ∣ (r + r) * q := ⟨r * q, by ring⟩
        omega
      have hp2 : p ≠ 2 := by rcases hp_odd with ⟨t, ht⟩; omega
      -- Factor N = p^e * m with e ≥ 1 and ¬ p ∣ m
      have : Fact (Nat.Prime p) := ⟨hp⟩
      set e := padicValNat p N
      have he1 : 1 ≤ e := one_le_padicValNat_of_dvd (by omega) hp_dvd
      have hpe_dvd : p ^ e ∣ N := pow_padicValNat_dvd
      set m := N / p ^ e
      have hNm : N = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
      have hpm : ¬ (p ∣ m) := by
        intro hdiv
        have : p ^ (e + 1) ∣ N := by
          rcases hdiv with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          rw [hNm, hq, pow_succ]; ring
        have := (padicValNat_dvd_iff_le (by omega : N ≠ 0)).mp this
        omega
      have hm_odd : Odd m := by
        by_contra h
        rw [Nat.not_odd_iff_even] at h
        rcases h with ⟨r, hr⟩
        rcases hodd with ⟨t, ht⟩
        rw [hNm, hr] at ht
        have : 2 ∣ p ^ e * (r + r) := ⟨p ^ e * r, by ring⟩
        omega
      have hm_lt : m < N := by
        have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        have hm_pos : 0 < m := by rcases hm_odd with ⟨t, ht⟩; omega
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ e * m := Nat.mul_lt_mul_of_pos_right hpe_gt hm_pos
          _ = N := hNm.symm
      have ihm : ((R2Set m).card : ℤ) = 2 * ∑ d ∈ m.divisors, chi8 d := ih m hm_lt hm_odd
      -- Multiplicativity of ∑_{d ∣ p^e * m} chi8 d
      have hcop : Nat.Coprime (p ^ e) m := Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr hpm)
      have hsum_mult : ∑ d ∈ N.divisors, chi8 d =
          (∑ j ∈ Finset.range (e + 1), chi8 p ^ j) * ∑ d ∈ m.divisors, chi8 d := by
        have hdiv_mul : N.divisors = ((p ^ e).divisors ×ˢ m.divisors).image (fun x => x.1 * x.2) := by
          ext d
          rw [hNm, Nat.mem_divisors, Finset.mem_image]
          have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
          have hm_ne : m ≠ 0 := by rcases hm_odd with ⟨t, ht⟩; omega
          constructor
          · rintro ⟨hd, _⟩
            refine ⟨(Nat.gcd d (p ^ e), Nat.gcd d m),
              Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hpe_ne⟩,
                Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hm_ne⟩⟩, ?_⟩
            rw [← hcop.gcd_mul d, Nat.gcd_eq_left hd]
          · rintro ⟨⟨a, b⟩, hab, rfl⟩
            rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hab
            exact ⟨mul_dvd_mul hab.1.1 hab.2.1, mul_ne_zero hpe_ne hm_ne⟩
        have hmul_div : ∀ a ∈ (p ^ e).divisors, ∀ b ∈ m.divisors,
            chi8 (a * b) = chi8 a * chi8 b := by
          intro a ha b hb
          have ha_odd : Odd a := by
            have hd := (Nat.mem_divisors.mp ha).1
            by_contra h; rw [Nat.not_odd_iff_even] at h
            rcases h with ⟨r, hr⟩; rcases hd with ⟨q, hq⟩
            have hpe_odd : Odd (p ^ e) := hp_odd.pow
            rcases hpe_odd with ⟨t, ht⟩
            rw [hq, hr] at ht
            have : 2 ∣ (r + r) * q := ⟨r * q, by ring⟩
            omega
          have hb_odd : Odd b := by
            have hd := (Nat.mem_divisors.mp hb).1
            by_contra h; rw [Nat.not_odd_iff_even] at h
            rcases h with ⟨r, hr⟩; rcases hd with ⟨q, hq⟩
            rcases hm_odd with ⟨t, ht⟩
            rw [hq, hr] at ht
            have : 2 ∣ (r + r) * q := ⟨r * q, by ring⟩
            omega
          exact chi8_mul ha_odd hb_odd
        rw [Finset.sum_mul_sum]
        have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
            ↑((p ^ e).divisors ×ˢ m.divisors) := by
          rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
          simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h1 h2
          have hc1 : Nat.Coprime a1 b2 := hcop.coprime_dvd_left h1.1.1 |>.coprime_dvd_right h2.2.1
          have hc2 : Nat.Coprime a2 b1 := hcop.coprime_dvd_left h2.1.1 |>.coprime_dvd_right h1.2.1
          have ha12 : a1 ∣ a2 := hc1.dvd_of_dvd_mul_right ⟨b1, by linarith⟩
          have ha21 : a2 ∣ a1 := hc2.dvd_of_dvd_mul_right ⟨b2, by linarith⟩
          have haeq : a1 = a2 := Nat.dvd_antisymm ha12 ha21
          have ha1_pos : 0 < a1 := Nat.pos_of_dvd_of_pos h1.1.1 (pow_pos hp.pos e)
          have hbeq : b1 = b2 := Nat.eq_of_mul_eq_mul_left ha1_pos (by dsimp at heq; rw [← haeq] at heq; exact heq)
          exact Prod.ext haeq hbeq
        rw [hdiv_mul, Finset.sum_image hinj, Finset.sum_product]
        have hstep : (∑ a ∈ (p ^ e).divisors, ∑ b ∈ m.divisors, chi8 (a * b)) =
            ∑ a ∈ (p ^ e).divisors, ∑ b ∈ m.divisors, chi8 a * chi8 b :=
          Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hmul_div a ha b hb
        rw [hstep]
        have hpdiv : (p ^ e).divisors = (Finset.range (e + 1)).image (fun j => p ^ j) := by
          ext d
          simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_range,
            pow_ne_zero e hp.ne_zero, and_true, ne_eq, not_false_eq_true]
          rw [Nat.dvd_prime_pow hp]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
          · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
        rw [hpdiv, Finset.sum_image (fun i _ j _ hij => Nat.pow_right_injective hp.two_le hij)]
        refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun b _ => ?_
        clear hj
        congr 1
        induction j with
        | zero => simp [chi8]
        | succ j ihj =>
          rw [pow_succ, chi8_mul hp_odd.pow hp_odd, ihj, pow_succ]
      rw [hsum_mult]
      -- Now split on p % 8 ∈ {1, 3} vs {5, 7}
      have hp8 : (p % 8 = 1 ∨ p % 8 = 3) ∨ (p % 8 = 5 ∨ p % 8 = 7) := by
        rcases hp_odd with ⟨t, ht⟩; omega
      rcases hp8 with hsplit | hinert
      · -- Case 1: p % 8 ∈ {1, 3}, chi8 p = 1, prove (R2Set N).card = (e + 1) * (R2Set m).card
        have hchi1 : chi8 p = 1 := by simp [chi8, hsplit]
        have hsum_e : ∑ j ∈ Finset.range (e + 1), chi8 p ^ j = (e + 1 : ℤ) := by
          simp [hchi1]
        rw [hsum_e, show 2 * ((e + 1 : ℤ) * ∑ d ∈ m.divisors, chi8 d) =
          (e + 1 : ℤ) * (2 * ∑ d ∈ m.divisors, chi8 d) by ring, ← ihm]
        suffices hcard : (R2Set N).card = (e + 1) * (R2Set m).card by
          rw [hcard]; push_cast; ring
        obtain ⟨π, hπnorm, hπprime, hπnconj⟩ := R2_split_prime hp hsplit
        have hπbar_norm : (star π).norm = (p : ℤ) := by rw [Zsqrtd.norm_conj, hπnorm]
        have hπbar_prime : ∀ a b : R2, star π ∣ a * b → star π ∣ a ∨ star π ∣ b := by
          intro a b ⟨w, hw⟩
          have hst := congrArg star hw
          simp only [star_mul, star_star] at hst
          have hd : π ∣ star b * star a := ⟨star w, by rw [hst, mul_comm]⟩
          rcases hπprime (star b) (star a) hd with ⟨c, hc⟩ | ⟨c, hc⟩
          · right; refine ⟨star c, ?_⟩
            have := congrArg star hc; simp only [star_mul, star_star] at this; rw [this, mul_comm]
          · left; refine ⟨star c, ?_⟩
            have := congrArg star hc; simp only [star_mul, star_star] at this; rw [this, mul_comm]
        have hπ_ndvd_pow_star : ∀ k : ℕ, ¬ (π ∣ star π ^ k) := by
          intro k
          induction k with
          | zero =>
            rintro ⟨w, hw⟩
            have h1 := congrArg Zsqrtd.norm hw
            rw [Zsqrtd.norm_mul, hπnorm, pow_zero, Zsqrtd.norm_one] at h1
            have hdvd1 : (p : ℤ) ∣ 1 := ⟨w.norm, h1⟩
            have hle := Int.le_of_dvd (by decide) hdvd1
            have := hp.two_le
            omega
          | succ k ihk =>
            rw [pow_succ]
            intro h
            rcases hπprime _ _ h with h1 | h2
            · exact ihk h1
            · exact hπnconj h2
        have hπ_ndvd_of_norm : ∀ w : R2, w.norm = (m : ℤ) → ¬ (π ∣ w) ∧ ¬ (star π ∣ w) := by
          intro w hw
          constructor
          · rintro ⟨c, hc⟩
            have := congrArg Zsqrtd.norm hc
            rw [Zsqrtd.norm_mul, hπnorm, hw] at this
            have : (p : ℤ) ∣ (m : ℤ) := ⟨c.norm, this⟩
            exact hpm (Int.ofNat_dvd.mp this)
          · rintro ⟨c, hc⟩
            have := congrArg Zsqrtd.norm hc
            rw [Zsqrtd.norm_mul, hπbar_norm, hw] at this
            have : (p : ℤ) ∣ (m : ℤ) := ⟨c.norm, this⟩
            exact hpm (Int.ofNat_dvd.mp this)
        -- Explicit bijection: (Fin (e + 1) × R2Set m) ≃ R2Set N
        let toR2 : ℤ × ℤ → R2 := fun x => ⟨x.1, x.2⟩
        let ofR2 : R2 → ℤ × ℤ := fun z => (z.re, z.im)
        have hnorm_of : ∀ z : R2, (ofR2 z).1 ^ 2 + 2 * (ofR2 z).2 ^ 2 = z.norm := fun z => by
          simp [ofR2, R2_norm_eq]
        have hcard_prod : (R2Set N).card = (Finset.univ ×ˢ R2Set m : Finset (Fin (e + 1) × (ℤ × ℤ))).card := by
          symm
          refine Finset.card_bij (fun (pair : Fin (e + 1) × (ℤ × ℤ)) _ =>
              ofR2 (π ^ pair.1.val * star π ^ (e - pair.1.val) * toR2 pair.2)) ?_ ?_ ?_
          · rintro ⟨j, x⟩ hx
            simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_R2Set_iff] at hx ⊢
            rw [hnorm_of, Zsqrtd.norm_mul, Zsqrtd.norm_mul, R2_norm_pow, R2_norm_pow,
              hπnorm, hπbar_norm]
            have hxn : (toR2 x).norm = (m : ℤ) := by rw [R2_norm_eq]; exact hx
            rw [hxn, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt), hNm]
            push_cast; ring
          · rintro ⟨j1, x1⟩ hx1 ⟨j2, x2⟩ hx2 heq
            simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_R2Set_iff] at hx1 hx2
            have hz : π ^ j1.val * star π ^ (e - j1.val) * toR2 x1 =
                π ^ j2.val * star π ^ (e - j2.val) * toR2 x2 := by
              exact Zsqrtd.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
            have hw1 : (toR2 x1).norm = (m : ℤ) := by rw [R2_norm_eq]; exact hx1
            have hw2 : (toR2 x2).norm = (m : ℤ) := by rw [R2_norm_eq]; exact hx2
            have hπ0 : π ≠ 0 := fun h => by rw [h] at hπnorm; simp at hπnorm; omega
            have hπb0 : star π ≠ 0 := fun h => by rw [h] at hπbar_norm; simp at hπbar_norm; omega
            have hj_eq : j1 = j2 := by
              by_contra hne
              have hlt_or : j1.val < j2.val ∨ j2.val < j1.val := by omega
              rcases hlt_or with hlt | hlt
              · -- Cancel π^j1 * star π^(e-j2)
                have hcancel : star π ^ (j2.val - j1.val) * toR2 x1 =
                    π ^ (j2.val - j1.val) * toR2 x2 := by
                  have hfac : π ^ j1.val * star π ^ (e - j2.val) *
                      (star π ^ (j2.val - j1.val) * toR2 x1) =
                      π ^ j1.val * star π ^ (e - j2.val) *
                      (π ^ (j2.val - j1.val) * toR2 x2) := by
                    have h1 : e - j2.val + (j2.val - j1.val) = e - j1.val := by omega
                    have h2 : j1.val + (j2.val - j1.val) = j2.val := by omega
                    calc π ^ j1.val * star π ^ (e - j2.val) * (star π ^ (j2.val - j1.val) * toR2 x1)
                        = π ^ j1.val * (star π ^ (e - j2.val) * star π ^ (j2.val - j1.val)) * toR2 x1 := by ring
                      _ = π ^ j1.val * star π ^ (e - j1.val) * toR2 x1 := by rw [← pow_add, h1]
                      _ = π ^ j2.val * star π ^ (e - j2.val) * toR2 x2 := hz
                      _ = (π ^ j1.val * π ^ (j2.val - j1.val)) * star π ^ (e - j2.val) * toR2 x2 := by rw [← pow_add, h2]
                      _ = π ^ j1.val * star π ^ (e - j2.val) * (π ^ (j2.val - j1.val) * toR2 x2) := by ring
                  have hnz : π ^ j1.val * star π ^ (e - j2.val) ≠ 0 :=
                    R2_mul_ne_zero (R2_pow_ne_zero hπ0 _) (R2_pow_ne_zero hπb0 _)
                  -- Zsqrtd (-2) is an integral domain (norm is multiplicative)
                  have hsub : (π ^ j1.val * star π ^ (e - j2.val)) *
                      (star π ^ (j2.val - j1.val) * toR2 x1 - π ^ (j2.val - j1.val) * toR2 x2) = 0 := by
                    rw [mul_sub, hfac, sub_self]
                  have hzn := congrArg Zsqrtd.norm hsub
                  rw [Zsqrtd.norm_mul] at hzn
                  simp only [Zsqrtd.norm_zero, mul_eq_zero] at hzn
                  rcases hzn with h0 | h0
                  · exact absurd ((R2_norm_eq_zero_iff _).mp h0) hnz
                  · exact sub_eq_zero.mp ((R2_norm_eq_zero_iff _).mp h0)
                have hd : π ∣ star π ^ (j2.val - j1.val) * toR2 x1 := by
                  rw [hcancel]
                  have hk : 1 ≤ j2.val - j1.val := by omega
                  refine ⟨π ^ (j2.val - j1.val - 1) * toR2 x2, ?_⟩
                  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
                rcases hπprime _ _ hd with h1 | h2
                · exact hπ_ndvd_pow_star _ h1
                · exact (hπ_ndvd_of_norm _ hw1).1 h2
              · have hcancel : star π ^ (j1.val - j2.val) * toR2 x2 =
                    π ^ (j1.val - j2.val) * toR2 x1 := by
                  have hfac : π ^ j2.val * star π ^ (e - j1.val) *
                      (star π ^ (j1.val - j2.val) * toR2 x2) =
                      π ^ j2.val * star π ^ (e - j1.val) *
                      (π ^ (j1.val - j2.val) * toR2 x1) := by
                    have h1 : e - j1.val + (j1.val - j2.val) = e - j2.val := by omega
                    have h2 : j2.val + (j1.val - j2.val) = j1.val := by omega
                    calc π ^ j2.val * star π ^ (e - j1.val) * (star π ^ (j1.val - j2.val) * toR2 x2)
                        = π ^ j2.val * (star π ^ (e - j1.val) * star π ^ (j1.val - j2.val)) * toR2 x2 := by ring
                      _ = π ^ j2.val * star π ^ (e - j2.val) * toR2 x2 := by rw [← pow_add, h1]
                      _ = π ^ j1.val * star π ^ (e - j1.val) * toR2 x1 := hz.symm
                      _ = (π ^ j2.val * π ^ (j1.val - j2.val)) * star π ^ (e - j1.val) * toR2 x1 := by rw [← pow_add, h2]
                      _ = π ^ j2.val * star π ^ (e - j1.val) * (π ^ (j1.val - j2.val) * toR2 x1) := by ring
                  have hnz : π ^ j2.val * star π ^ (e - j1.val) ≠ 0 :=
                    R2_mul_ne_zero (R2_pow_ne_zero hπ0 _) (R2_pow_ne_zero hπb0 _)
                  have hsub : (π ^ j2.val * star π ^ (e - j1.val)) *
                      (star π ^ (j1.val - j2.val) * toR2 x2 - π ^ (j1.val - j2.val) * toR2 x1) = 0 := by
                    rw [mul_sub, hfac, sub_self]
                  have hzn := congrArg Zsqrtd.norm hsub
                  rw [Zsqrtd.norm_mul] at hzn
                  simp only [Zsqrtd.norm_zero, mul_eq_zero] at hzn
                  rcases hzn with h0 | h0
                  · exact absurd ((R2_norm_eq_zero_iff _).mp h0) hnz
                  · exact sub_eq_zero.mp ((R2_norm_eq_zero_iff _).mp h0)
                have hd : π ∣ star π ^ (j1.val - j2.val) * toR2 x2 := by
                  rw [hcancel]
                  have hk : 1 ≤ j1.val - j2.val := by omega
                  refine ⟨π ^ (j1.val - j2.val - 1) * toR2 x1, ?_⟩
                  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
                rcases hπprime _ _ hd with h1 | h2
                · exact hπ_ndvd_pow_star _ h1
                · exact (hπ_ndvd_of_norm _ hw2).1 h2
            subst hj_eq
            have hnz : π ^ j1.val * star π ^ (e - j1.val) ≠ 0 :=
              R2_mul_ne_zero (R2_pow_ne_zero hπ0 _) (R2_pow_ne_zero hπb0 _)
            have hsub : (π ^ j1.val * star π ^ (e - j1.val)) * (toR2 x1 - toR2 x2) = 0 := by
              rw [mul_sub, hz, sub_self]
            have hzn := congrArg Zsqrtd.norm hsub
            rw [Zsqrtd.norm_mul] at hzn
            simp only [Zsqrtd.norm_zero, mul_eq_zero] at hzn
            have hx_eq : toR2 x1 = toR2 x2 := by
              rcases hzn with h0 | h0
              · exact absurd ((R2_norm_eq_zero_iff _).mp h0) hnz
              · exact sub_eq_zero.mp ((R2_norm_eq_zero_iff _).mp h0)
            exact Prod.ext rfl (Prod.ext (congrArg Zsqrtd.re hx_eq) (congrArg Zsqrtd.im hx_eq))
          · -- Surjectivity: factor out π and star π from any z with z.norm = p^e * m
            intro y hy
            rw [mem_R2Set_iff] at hy
            have hstep_factor : ∀ (k : ℕ) (z : R2), z.norm = (p : ℤ) ^ k * (m : ℤ) →
                ∃ (j : ℕ) (w : R2), j ≤ k ∧ w.norm = (m : ℤ) ∧
                  z = π ^ j * star π ^ (k - j) * w := by
              intro k
              induction k with
              | zero =>
                intro z hz
                exact ⟨0, z, le_rfl, by simpa using hz, by simp⟩
              | succ k ihk =>
                intro z hz
                have hpz : (p : R2) ∣ z * star z := by
                  rw [R2_mul_star, hz]
                  refine ⟨((p : ℤ) ^ k * (m : ℤ) : R2), ?_⟩
                  push_cast; rw [pow_succ']; ring
                have hπ_dvd_p : π ∣ (p : R2) := ⟨star π, by rw [R2_mul_star, hπnorm]; simp⟩
                have hπz : π ∣ z * star z := dvd_trans hπ_dvd_p hpz
                rcases hπprime z (star z) hπz with ⟨z1, hz1⟩ | ⟨z1, hz1⟩
                · have hz1n : z1.norm = (p : ℤ) ^ k * (m : ℤ) := by
                    have := congrArg Zsqrtd.norm hz1
                    rw [Zsqrtd.norm_mul, hπnorm, hz, pow_succ'] at this
                    have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
                    nlinarith
                  obtain ⟨j, w, hjk, hwn, hzw⟩ := ihk z1 hz1n
                  refine ⟨j + 1, w, by omega, hwn, ?_⟩
                  rw [hz1, hzw, Nat.succ_sub_succ, pow_succ']; ring
                · have hbar_z : star π ∣ z := by
                    refine ⟨star z1, ?_⟩
                    have := congrArg star hz1
                    simp only [star_mul, star_star] at this
                    rw [this, mul_comm]
                  rcases hbar_z with ⟨z1, hz1⟩
                  have hz1n : z1.norm = (p : ℤ) ^ k * (m : ℤ) := by
                    have := congrArg Zsqrtd.norm hz1
                    rw [Zsqrtd.norm_mul, hπbar_norm, hz, pow_succ'] at this
                    have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
                    nlinarith
                  obtain ⟨j, w, hjk, hwn, hzw⟩ := ihk z1 hz1n
                  refine ⟨j, w, by omega, hwn, ?_⟩
                  have hsub : k + 1 - j = (k - j) + 1 := by omega
                  rw [hz1, hzw, hsub, pow_succ']; ring
            have hyn : (toR2 y).norm = (p : ℤ) ^ e * (m : ℤ) := by
              rw [R2_norm_eq, hy, hNm]; push_cast; ring
            obtain ⟨j, w, hje, hwn, hzw⟩ := hstep_factor e (toR2 y) hyn
            refine ⟨(⟨j, by omega⟩, ofR2 w), ?_, ?_⟩
            · simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_R2Set_iff]
              rw [hnorm_of, hwn]
            · have htw : toR2 (ofR2 w) = w := Zsqrtd.ext rfl rfl
              rw [htw, ← hzw]
        rw [hcard_prod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      · -- Case 2: p % 8 ∈ {5, 7}, chi8 p = -1
        have hchi_neg : chi8 p = -1 := by
          unfold chi8
          have hnot : ¬ (p % 8 = 1 ∨ p % 8 = 3) := by omega
          simp [hnot, hinert]
        have hsum_e : ∑ j ∈ Finset.range (e + 1), chi8 p ^ j = if Even e then 1 else 0 := by
          rw [hchi_neg]
          clear hNm hpe_dvd hpm hsum_mult hchi_neg hcop hm_lt ihm he1
          induction e with
          | zero => simp
          | succ e ihe =>
            rw [Finset.sum_range_succ, ihe]
            by_cases he : Even e
            · have hno : ¬ Even (e + 1) := by rcases he with ⟨t, rfl⟩; intro ⟨s, hs⟩; omega
              have hpow : (-1 : ℤ) ^ (e + 1) = -1 := by
                rcases he with ⟨t, rfl⟩; rw [show t + t + 1 = 2 * t + 1 by ring, pow_add, pow_mul]; norm_num
              simp [he, hno, hpow]
            · have he' : Even (e + 1) := by
                rw [Nat.not_even_iff_odd] at he; rcases he with ⟨t, rfl⟩; exact ⟨t + 1, by omega⟩
              have hpow : (-1 : ℤ) ^ (e + 1) = 1 := by
                rcases he' with ⟨t, ht⟩; rw [ht, show t + t = 2 * t by ring, pow_mul]; norm_num
              simp [he, he', hpow]
        -- Inert prime lemma: p ∣ x^2 + 2 y^2 → p ∣ x ∧ p ∣ y
        have hinert_dvd : ∀ x y : ℤ, (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 → (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
          intro x y hd
          have hpy : (p : ℤ) ∣ y := by
            by_contra hny
            have hy_nz : (y : ZMod p) ≠ 0 := by
              rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
            have h0 : ((x ^ 2 + 2 * y ^ 2 : ℤ) : ZMod p) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
            push_cast at h0
            let t : ZMod p := (x : ZMod p) * (y : ZMod p)⁻¹
            have ht2 : t ^ 2 + 2 = 0 := by
              dsimp only [t]
              have : (x : ZMod p) ^ 2 * ((y : ZMod p)⁻¹) ^ 2 + 2 * ((y : ZMod p) * (y : ZMod p)⁻¹) ^ 2 =
                  ((x : ZMod p) ^ 2 + 2 * (y : ZMod p) ^ 2) * ((y : ZMod p)⁻¹) ^ 2 := by ring
              rw [mul_inv_cancel₀ hy_nz, one_pow, mul_one, h0, zero_mul] at this
              linear_combination this
            have hex : ∃ s : ℤ, (p : ℤ) ∣ s ^ 2 + 2 := by
              refine ⟨(t.val : ℤ), ?_⟩
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast
              rw [ZMod.natCast_zmod_val]
              exact ht2
            have := (R2_neg_two_sq_iff hp2).mp hex
            omega
          refine ⟨?_, hpy⟩
          rcases hpy with ⟨y', rfl⟩
          have hx2 : (p : ℤ) ∣ x ^ 2 := by
            rcases hd with ⟨k, hk⟩
            refine ⟨k - 2 * p * y' ^ 2, ?_⟩
            linarith
          have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          exact hp_int.dvd_or_dvd (by simpa [sq] using hx2) |>.elim id id
        -- Therefore R2Set (p^e * m) has same cardinality as R2Set m if Even e, else 0!
        have hstep_inert : ∀ k : ℕ,
            (R2Set (p ^ k * m)).card = if Even k then (R2Set m).card else 0 := by
          intro k
          induction k using Nat.strong_induction_on with
          | h k ihk =>
            match k with
            | 0 => simp
            | 1 =>
              simp only [pow_one, show ¬ Even (1 : ℕ) by decide, ↓reduceIte]
              unfold R2Set
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              rintro ⟨x, y⟩ _ hxy
              have hd : (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 := ⟨m, by rw [hxy]; push_cast; ring⟩
              obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := hinert_dvd x y hd
              have hp2_dvd : (p : ℤ) ∣ (m : ℤ) := by
                refine ⟨x' ^ 2 + 2 * y' ^ 2, ?_⟩
                have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
                have : (p : ℤ) * ((p : ℤ) * (x' ^ 2 + 2 * y' ^ 2)) = (p : ℤ) * (m : ℤ) := by
                  push_cast at hxy; linarith
                nlinarith
              exact hpm (Int.ofNat_dvd.mp hp2_dvd)
            | k' + 2 =>
              have hbij : (R2Set (p ^ (k' + 2) * m)).card = (R2Set (p ^ k' * m)).card := by
                symm
                refine Finset.card_bij (fun q _ => ((p : ℤ) * q.1, (p : ℤ) * q.2)) ?_ ?_ ?_
                · rintro ⟨x, y⟩ hxy
                  rw [mem_R2Set_iff] at hxy ⊢
                  push_cast at hxy ⊢
                  rw [pow_add]
                  linear_combination (p : ℤ) ^ 2 * hxy
                · rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
                  simp only [Prod.mk.injEq] at heq
                  have hp0 : (p : ℤ) ≠ 0 := by omega
                  exact Prod.ext (mul_left_cancel₀ hp0 heq.1) (mul_left_cancel₀ hp0 heq.2)
                · rintro ⟨x, y⟩ hxy
                  rw [mem_R2Set_iff] at hxy
                  have hd : (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 := by
                    refine ⟨(p : ℤ) ^ (k' + 1) * (m : ℤ), ?_⟩
                    rw [hxy, pow_succ']; push_cast; ring
                  obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := hinert_dvd x y hd
                  refine ⟨(x', y'), ?_, rfl⟩
                  rw [mem_R2Set_iff]
                  have hp_pos : (0 : ℤ) < (p : ℤ) := by have := hp.pos; omega
                  have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
                  have : (p : ℤ) ^ 2 * (x' ^ 2 + 2 * y' ^ 2) = (p : ℤ) ^ 2 * ((p ^ k' * m : ℕ) : ℤ) := by
                    push_cast at hxy ⊢
                    rw [pow_add] at hxy
                    linarith
                  nlinarith
              rw [hbij, ihk k' (by omega)]
              have hev_iff : Even (k' + 2) ↔ Even k' := by
                constructor
                · rintro ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
                · rintro ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
              simp [hev_iff]
        rw [hNm, hstep_inert e, hsum_e]
        split_ifs
        · simpa using ihm
        · simp

end ZsqrtdNegTwo

/-- **Lemma 3.5 (`arXiv:2612.30858`)**: If `N ≡ 3 (mod 8)`, then `d(N)` is even and
`rCount 3 N % 2 = (N.divisors.card / 2) % 2`. -/
lemma rCount_three_mod_two_of_mod_eight_eq_three {N : ℕ} (h : N % 8 = 3) :
    Even N.divisors.card ∧ rCount 3 N % 2 = (N.divisors.card / 2) % 2 := by
  have hN : 1 ≤ N := by omega
  have hodd : Odd N := ⟨N / 2, by omega⟩
  have hnsq : ¬ ∃ a : ℕ, N = a ^ 2 := not_square_of_mod_four_eq_three (by omega)
  have hdev : Even N.divisors.card := even_card_divisors_of_not_square hN hnsq
  refine ⟨hdev, ?_⟩
  -- Step 1: rCount 3 N % 2 = R(N) % 2 where R(N) = #{(a,b) ∈ ℤ_{≥1}^2 : a^2 + 2 b^2 = N}
  set RPos := (Fintype.piFinset fun _ : Fin 2 => Finset.Icc 1 N).filter
    (fun p => p 0 ^ 2 + 2 * p 1 ^ 2 = N)
  have hr3_eq : rCount 3 N % 2 = RPos.card % 2 := by
    unfold rCount
    set S := (Fintype.piFinset fun _ : Fin 3 => Finset.Icc 1 N).filter (fun a => ∑ i, a i ^ 2 = N)
    let σ : (Fin 3 → ℕ) → (Fin 3 → ℕ) := fun a => ![a 0, a 2, a 1]
    have hmem : ∀ a ∈ S, σ a ∈ S := by
      intro a ha
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_three] at ha ⊢
      refine ⟨fun i => by fin_cases i <;> exact ha.1 _, ?_⟩
      change a 0 ^ 2 + a 2 ^ 2 + a 1 ^ 2 = N; omega
    have hinv : ∀ a ∈ S, σ (σ a) = a := fun a _ => by ext i; fin_cases i <;> rfl
    rw [card_mod_two_eq_fixed S σ hmem hinv]
    congr 1
    refine Finset.card_bij (fun a _ => ![a 0, a 1]) ?_ ?_ ?_
    · intro a ha
      simp only [S, RPos, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_three] at ha ⊢
      have h21 : a 2 = a 1 := congrFun ha.2 1
      refine ⟨fun i => by fin_cases i <;> simp [ha.1.1 0, ha.1.1 1], ?_⟩
      change a 0 ^ 2 + 2 * a 1 ^ 2 = N
      rw [h21] at ha; omega
    · intro a1 ha1 a2 ha2 heq
      simp only [S, Finset.mem_filter] at ha1 ha2
      have h0 : a1 0 = a2 0 := congrFun heq 0
      have h1 : a1 1 = a2 1 := congrFun heq 1
      have h21 : a1 2 = a1 1 := congrFun ha1.2 1
      have h22 : a2 2 = a2 1 := congrFun ha2.2 1
      ext i; fin_cases i
      · exact h0
      · exact h1
      · dsimp; rw [h21, h22, h1]
    · intro p hp
      simp only [RPos, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hp
      refine ⟨![p 0, p 1, p 1], ?_, by ext i; fin_cases i <;> rfl⟩
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_three]
      refine ⟨⟨fun i => by fin_cases i <;> simp [hp.1 0, hp.1 1], ?_⟩, ?_⟩
      · change p 0 ^ 2 + p 1 ^ 2 + p 1 ^ 2 = N; omega
      · ext i; fin_cases i <;> rfl
  -- Step 2: (R2Set N).card = 4 * RPos.card (since N ≡ 3 mod 8 forces x ≠ 0 and y ≠ 0)
  have hrho4 : (R2Set N).card = 4 * RPos.card := by
    let signs : Finset (ℤ × ℤ) := {(1, 1), (1, -1), (-1, 1), (-1, -1)}
    have hscard : signs.card = 4 := by decide
    rw [← hscard, ← Finset.card_product]
    symm
    refine Finset.card_bij (fun (q : (ℤ × ℤ) × (Fin 2 → ℕ)) _ =>
        (q.1.1 * (q.2 0 : ℤ), q.1.2 * (q.2 1 : ℤ))) ?_ ?_ ?_
    · rintro ⟨⟨s1, s2⟩, p⟩ hq
      simp only [Finset.mem_product, RPos, Finset.mem_filter, signs,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
      rw [mem_R2Set_iff]
      have hs1 : s1 ^ 2 = 1 := by rcases hq.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
      have hs2 : s2 ^ 2 = 1 := by rcases hq.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
      have hp := hq.2.2
      calc (s1 * (p 0 : ℤ)) ^ 2 + 2 * (s2 * (p 1 : ℤ)) ^ 2
          = s1 ^ 2 * (p 0 : ℤ) ^ 2 + 2 * (s2 ^ 2 * (p 1 : ℤ) ^ 2) := by ring
        _ = (p 0 : ℤ) ^ 2 + 2 * (p 1 : ℤ) ^ 2 := by rw [hs1, hs2]; ring
        _ = (N : ℤ) := by exact_mod_cast hp
    · rintro ⟨⟨s1, s2⟩, p⟩ hp ⟨⟨t1, t2⟩, q⟩ hq heq
      simp only [Finset.mem_product, RPos, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
        signs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp hq heq
      have hp0 : (0 : ℤ) < (p 0 : ℤ) := by have := (hp.2.1 0).1; omega
      have hp1 : (0 : ℤ) < (p 1 : ℤ) := by have := (hp.2.1 1).1; omega
      have hq0 : (0 : ℤ) < (q 0 : ℤ) := by have := (hq.2.1 0).1; omega
      have hq1 : (0 : ℤ) < (q 1 : ℤ) := by have := (hq.2.1 1).1; omega
      have hs1 : s1 = 1 ∨ s1 = -1 := by rcases hp.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have hs2 : s2 = 1 ∨ s2 = -1 := by rcases hp.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      have ht1 : t1 = 1 ∨ t1 = -1 := by rcases hq.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have ht2 : t2 = 1 ∨ t2 = -1 := by rcases hq.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      have hst1 : s1 = t1 ∧ p 0 = q 0 := by rcases hs1 with rfl | rfl <;> rcases ht1 with rfl | rfl <;> omega
      have hst2 : s2 = t2 ∧ p 1 = q 1 := by rcases hs2 with rfl | rfl <;> rcases ht2 with rfl | rfl <;> omega
      refine Prod.ext (Prod.ext hst1.1 hst2.1) ?_
      ext i; fin_cases i
      · exact hst1.2
      · exact hst2.2
    · rintro ⟨x, y⟩ hxy
      rw [mem_R2Set_iff] at hxy
      have hx0 : x ≠ 0 := by
        intro hx; subst hx
        have : 2 ∣ N := by
          have : (2 : ℤ) ∣ (N : ℤ) := ⟨y ^ 2, by linarith⟩
          exact Int.ofNat_dvd.mp this
        omega
      have hy0 : y ≠ 0 := by
        intro hy; subst hy
        apply hnsq
        refine ⟨x.natAbs, ?_⟩
        have : (N : ℤ) = (x.natAbs : ℤ) ^ 2 := by rw [← hxy]; simp [sq_abs]
        exact_mod_cast this
      let s1 : ℤ := if 0 < x then 1 else -1
      let s2 : ℤ := if 0 < y then 1 else -1
      have hxa : 1 ≤ x.natAbs := by omega
      have hya : 1 ≤ y.natAbs := by omega
      have hsum : x.natAbs ^ 2 + 2 * y.natAbs ^ 2 = N := by
        have : ((x.natAbs ^ 2 + 2 * y.natAbs ^ 2 : ℕ) : ℤ) = (N : ℤ) := by
          push_cast; rw [← hxy]; simp [sq_abs]
        exact_mod_cast this
      have hxle : x.natAbs ≤ N := by nlinarith
      have hyle : y.natAbs ≤ N := by nlinarith
      refine ⟨((s1, s2), ![x.natAbs, y.natAbs]), ?_, ?_⟩
      · simp only [Finset.mem_product, RPos, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
          signs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨?_, ⟨fun i => by fin_cases i <;> simp [hxa, hxle, hya, hyle], hsum⟩⟩
        dsimp only [s1, s2]; split_ifs <;> simp
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq]
        dsimp only [s1, s2]; constructor <;> split_ifs <;> omega
  -- Step 3: Dirichlet's formula gives 2 * RPos.card = d(N) - 2 * D⁻
  have hdir := dirichlet_x2_add_2y2 hodd
  rw [hrho4] at hdir
  set Dminus := N.divisors.filter fun d => d % 8 = 5 ∨ d % 8 = 7
  have hsum_chi : ∑ d ∈ N.divisors, chi8 d = (N.divisors.card : ℤ) - 2 * (Dminus.card : ℤ) := by
    have hsplit : ∑ d ∈ N.divisors, chi8 d =
        (∑ d ∈ N.divisors.filter (fun d => d % 8 = 5 ∨ d % 8 = 7), chi8 d) +
        (∑ d ∈ N.divisors.filter (fun d => ¬ (d % 8 = 5 ∨ d % 8 = 7)), chi8 d) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hneg : ∑ d ∈ Dminus, chi8 d = -(Dminus.card : ℤ) := by
      have : ∀ d ∈ Dminus, chi8 d = -1 := by
        intro d hd
        simp only [Dminus, Finset.mem_filter] at hd
        unfold chi8
        have : ¬ (d % 8 = 1 ∨ d % 8 = 3) := by omega
        simp [this, hd.2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
    have hpos : ∑ d ∈ N.divisors.filter (fun d => ¬ (d % 8 = 5 ∨ d % 8 = 7)), chi8 d =
        ((N.divisors.filter (fun d => ¬ (d % 8 = 5 ∨ d % 8 = 7))).card : ℤ) := by
      have : ∀ d ∈ N.divisors.filter (fun d => ¬ (d % 8 = 5 ∨ d % 8 = 7)), chi8 d = 1 := by
        intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        have hd_odd : d % 2 = 1 := by
          rcases hd.1.1 with ⟨q, hq⟩
          rcases hodd with ⟨t, ht⟩
          by_contra h0
          obtain ⟨r, rfl⟩ : ∃ r, d = 2 * r := ⟨d / 2, by omega⟩
          rw [hq] at ht
          have : 2 ∣ 2 * r * q := ⟨r * q, by ring⟩
          omega
        have hnot57 := hd.2
        have : d % 8 = 1 ∨ d % 8 = 3 := by omega
        simp [chi8, this]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_add : Dminus.card + (N.divisors.filter (fun d => ¬ (d % 8 = 5 ∨ d % 8 = 7))).card =
        N.divisors.card := card_filter_add_not N.divisors (fun d => d % 8 = 5 ∨ d % 8 = 7)
    rw [hsplit, hneg, hpos]
    omega
  -- Step 4: Dminus.card is even via fixed-point-free involution d ↦ N / d
  have hDm_even : Even Dminus.card := by
    have hN0 : N ≠ 0 := by omega
    have hmem : ∀ d ∈ Dminus, N / d ∈ Dminus := by
      intro d hd
      simp only [Dminus, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      refine ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hN0⟩, ?_⟩
      have hmul : d * (N / d) = N := Nat.mul_div_cancel' hd.1.1
      have hmod : (d % 8 * ((N / d) % 8)) % 8 = 3 := by
        rw [← Nat.mul_mod, hmul]; exact h
      rcases hd.2 with h5 | h5 <;> rw [h5] at hmod <;> omega
    have hinv : ∀ d ∈ Dminus, N / (N / d) = d := fun d hd =>
      Nat.div_div_self (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 hN0
    have hfix : (Dminus.filter fun d => N / d = d) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd heq
      simp only [Dminus, Finset.mem_filter, Nat.mem_divisors] at hd
      have hmul : d * d = N := by
        have := Nat.mul_div_cancel' hd.1.1
        rw [heq] at this; exact this
      exact hnsq ⟨d, by rw [sq, hmul]⟩
    have hmod := card_mod_two_eq_fixed Dminus (fun d => N / d) hmem hinv
    rw [hfix, Finset.card_empty] at hmod
    exact Nat.even_iff.mpr hmod
  rw [hr3_eq]
  rcases hdev with ⟨half, hhalf⟩
  rcases hDm_even with ⟨dm, hdm⟩
  rw [hsum_chi] at hdir
  omega

end OverpartitionParityBias
