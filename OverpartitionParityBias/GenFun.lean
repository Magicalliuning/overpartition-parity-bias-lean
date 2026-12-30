module

public import OverpartitionParityBias.Defs
public import OverpartitionParityBias.SumOfSquares
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

public section

namespace OverpartitionParityBias

noncomputable section

open PowerSeries

/-!
# Generating function, Gauss theta identity, and master congruences (`arXiv:2612.30858`)

Self-contained finite-truncation formal power series proofs of:
1. Bhoria–Eyyunni–Santra generating function at `w = -1`:
   `∑ M_1(n) q^n = ∏_{j≥1} (1 + 3 q^j) / (1 + q^j)` (via largest-part decomposition +
   finite Cauchy `q`-binomial identity).
2. Gauss's theta identity:
   `∏_{j≥1} (1 - q^(2j))(1 - q^(2j-1))^2 = 1 + 2 ∑_{m≥1} (-1)^m q^(m^2)`
   (via exact finite Jacobi triple product polynomial functional equation).
3. Factorization `∑ M_k(n) q^n = φ(-q)^k P(q)^k` (Lemma 3.1) and Master Congruences
   modulo `2^(α+3)` and `2^(α+4)` (Proposition 3.3, equations (17)–(18)).
4. Single-colour congruence (Lemma 2.1) and `eq:orbits4` via `(1 + 2 H)^k`.
-/

/-! ### Truncated equality `eqMod` and explicit geometric series in `PowerSeries ℤ` -/

private def eqMod (N : ℕ) (f g : PowerSeries ℤ) : Prop :=
  ∀ n ≤ N, PowerSeries.coeff n f = PowerSeries.coeff n g

private lemma eqMod_refl (N : ℕ) (f : PowerSeries ℤ) : eqMod N f f := fun _ _ => rfl

private lemma eqMod_symm {N : ℕ} {f g : PowerSeries ℤ} (h : eqMod N f g) : eqMod N g f :=
  fun n hn => (h n hn).symm

private lemma eqMod_trans {N : ℕ} {f g h : PowerSeries ℤ}
    (h1 : eqMod N f g) (h2 : eqMod N g h) : eqMod N f h :=
  fun n hn => (h1 n hn).trans (h2 n hn)

private lemma eqMod_add {N : ℕ} {f1 f2 g1 g2 : PowerSeries ℤ}
    (hf : eqMod N f1 f2) (hg : eqMod N g1 g2) : eqMod N (f1 + g1) (f2 + g2) := by
  intro n hn
  simp only [map_add, hf n hn, hg n hn]

private lemma eqMod_sub {N : ℕ} {f1 f2 g1 g2 : PowerSeries ℤ}
    (hf : eqMod N f1 f2) (hg : eqMod N g1 g2) : eqMod N (f1 - g1) (f2 - g2) := by
  intro n hn
  simp only [map_sub, hf n hn, hg n hn]

private lemma eqMod_mul {N : ℕ} {f1 f2 g1 g2 : PowerSeries ℤ}
    (hf : eqMod N f1 f2) (hg : eqMod N g1 g2) : eqMod N (f1 * g1) (f2 * g2) := by
  intro n hn
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum := Finset.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma eqMod_pow {N : ℕ} {f g : PowerSeries ℤ} (h : eqMod N f g) (k : ℕ) :
    eqMod N (f ^ k) (g ^ k) := by
  induction k with
  | zero => exact eqMod_refl N 1
  | succ k ih => rw [pow_succ, pow_succ]; exact eqMod_mul ih h

private lemma eqMod_sum {ι : Type*} (s : Finset ι) {N : ℕ} (f g : ι → PowerSeries ℤ)
    (h : ∀ i ∈ s, eqMod N (f i) (g i)) :
    eqMod N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro n hn
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi n hn

private lemma eqMod_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {N : ℕ}
    (f g : ι → PowerSeries ℤ) (h : ∀ i ∈ s, eqMod N (f i) (g i)) :
    eqMod N (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => exact eqMod_refl N 1
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact eqMod_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma eqMod_X_pow_mul_zero {N m : ℕ} (hm : N < m) (f : PowerSeries ℤ) :
    eqMod N ((PowerSeries.X : PowerSeries ℤ) ^ m * f) 0 := by
  intro n hn
  rw [map_zero, PowerSeries.coeff_X_pow_mul']
  rw [ite_eq_right (by omega)]

/-- Explicit geometric series `∑_{r ≥ 0} a^r X^(r * j)` (`j ≥ 1`). -/
private def geomPow (a : ℤ) (j : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if j ∣ n then a ^ (n / j) else 0

private lemma coeff_geomPow (a : ℤ) (j n : ℕ) :
    PowerSeries.coeff n (geomPow a j) = if j ∣ n then a ^ (n / j) else 0 :=
  PowerSeries.coeff_mk n _

private lemma one_sub_mul_geomPow (a : ℤ) {j : ℕ} (hj : 1 ≤ j) :
    (1 - PowerSeries.C a * (PowerSeries.X : PowerSeries ℤ) ^ j) * geomPow a j = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  rw [coeff_geomPow, PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst hn0
    have hlt : ¬ (j ≤ 0) := by omega
    simp [hlt]
  · simp only [hn0, ↓reduceIte]
    by_cases hle : j ≤ n
    · rw [ite_eq_left hle, coeff_geomPow]
      have hdvd_iff : j ∣ n ↔ j ∣ (n - j) := by
        have hn_eq : n = (n - j) + j := (Nat.sub_add_cancel hle).symm
        conv_lhs => rw [hn_eq]
        exact Nat.dvd_add_left (dvd_refl j)
      by_cases hd : j ∣ n
      · have hd' : j ∣ (n - j) := hdvd_iff.mp hd
        rw [ite_eq_left hd, ite_eq_left hd']
        have hdiv : n / j = (n - j) / j + 1 := by
          rcases hd' with ⟨q, hq⟩
          have hnj : n = j * (q + 1) := by
            rw [Nat.mul_add, mul_one, ← hq, Nat.sub_add_cancel hle]
          rw [hq, hnj, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
        rw [hdiv, pow_succ']
        ring
      · have hd' : ¬ (j ∣ (n - j)) := fun h => hd (hdvd_iff.mpr h)
        rw [ite_eq_right hd, ite_eq_right hd', mul_zero, sub_zero]
    · rw [ite_eq_right hle, mul_zero, sub_zero]
      have hnd : ¬ (j ∣ n) := fun h => hle (Nat.le_of_dvd (by omega) h)
      rw [ite_eq_right hnd]

private def invOneSubX (j : ℕ) : PowerSeries ℤ := geomPow 1 j
private def invOneAddX (j : ℕ) : PowerSeries ℤ := geomPow (-1) j

private lemma one_sub_X_pow_mul_inv {j : ℕ} (hj : 1 ≤ j) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) * invOneSubX j = 1 := by
  have h := one_sub_mul_geomPow 1 hj
  simpa [invOneSubX] using h

private lemma one_add_X_pow_mul_inv {j : ℕ} (hj : 1 ≤ j) :
    (1 + (PowerSeries.X : PowerSeries ℤ) ^ j) * invOneAddX j = 1 := by
  have h := one_sub_mul_geomPow (-1) hj
  simpa [invOneAddX, sub_eq_add_neg, neg_mul] using h

private lemma coeff_X_pow_mul_invOneSubX {j n : ℕ} (hj : 1 ≤ j) :
    PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ j * invOneSubX j) =
      if 1 ≤ n ∧ j ∣ n then 1 else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hle : j ≤ n
  · rw [ite_eq_left hle, invOneSubX, coeff_geomPow]
    have hdvd_iff : j ∣ (n - j) ↔ j ∣ n := by
      have hn_eq : n = (n - j) + j := (Nat.sub_add_cancel hle).symm
      conv_rhs => rw [hn_eq]
      exact (Nat.dvd_add_left (dvd_refl j)).symm
    by_cases hd : j ∣ n
    · rw [ite_eq_left (hdvd_iff.mpr hd), ite_eq_left ⟨by omega, hd⟩, one_pow]
    · rw [ite_eq_right (fun h => hd (hdvd_iff.mp h)), ite_eq_right (fun h => hd h.2)]
  · rw [ite_eq_right hle]
    have hnd : ¬ (1 ≤ n ∧ j ∣ n) := fun ⟨h1, hd⟩ => hle (Nat.le_of_dvd (by omega) hd)
    rw [ite_eq_right hnd]

/-! ### Part 1: Combinatorial GF `M_1` = finite product `∏_{j=1}^N (1 + 3 X^j)/(1 + X^j)` -/

private def M1Series : PowerSeries ℤ := PowerSeries.mk M1

private lemma coeff_M1Series (n : ℕ) : PowerSeries.coeff n M1Series = M1 n :=
  PowerSeries.coeff_mk n M1

private lemma coeff_finset_prod_eq {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (∏ i ∈ s, f i) =
      ∑ μ ∈ (Fintype.piFinset fun _ : s => Finset.range (n + 1)).filter
        (fun μ => ∑ i : s, μ i = n), ∏ i : s, PowerSeries.coeff (μ i) (f i.1) := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn
      have hset : ((Fintype.piFinset fun _ : (∅ : Finset ι) => Finset.range 1).filter
          (fun μ => ∑ i : (∅ : Finset ι), μ i = 0)) = {Fin.elim0 ∘ (fun i => absurd i.2 (Finset.notMem_empty _))} := by
        ext μ; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty]
        constructor
        · intro _; ext ⟨x, hx⟩; exact absurd hx (Finset.notMem_empty _)
        · intro _; refine ⟨fun ⟨x, hx⟩ => absurd hx (Finset.notMem_empty _), trivial⟩
      rw [hset, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
      simp
    · simp only [hn, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro μ hμ
      simp only [Finset.mem_filter, Finset.univ_eq_empty, Finset.sum_empty] at hμ
      exact absurd hμ.2.symm hn
  | insert a s has ih =>
    rw [Finset.prod_insert has, PowerSeries.coeff_mul]
    have hsplit : ∀ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (f a) * PowerSeries.coeff p.2 (∏ i ∈ s, f i) =
        ∑ μ ∈ (Fintype.piFinset fun _ : s => Finset.range (p.2 + 1)).filter
          (fun μ => ∑ i : s, μ i = p.2),
          PowerSeries.coeff p.1 (f a) * ∏ i : s, PowerSeries.coeff (μ i) (f i.1) := by
      intro p _
      rw [ih p.2, Finset.mul_sum]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sigma']
    refine Finset.sum_bij (fun (q : Σ p : ℕ × ℕ, (s → ℕ)) _ =>
        fun (x : ↥(insert a s)) =>
          if hx : x.1 = a then q.1.1 else q.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨⟨p1, p2⟩, μ⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
        Fintype.mem_piFinset, Finset.mem_range] at hq ⊢
      refine ⟨fun x => ?_, ?_⟩
      · split_ifs with hx
        · omega
        · have := hq.2.1 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩; omega
      · -- Sum over insert a s splits into a + s
        let a' : ↥(insert a s) := ⟨a, Finset.mem_insert_self a s⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a')]
        simp only [a', ↓reduceDIte]
        have herase : ∑ x ∈ (Finset.univ : Finset ↥(insert a s)).erase a',
            (if hx : x.1 = a then p1 else μ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩) =
            ∑ i : s, μ i := by
          refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left
              (fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h))⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x1 _ x2 _ heq
            exact Subtype.ext (congrArg (fun z : s => z.1) heq)
          · intro i _
            refine ⟨⟨i.1, Finset.mem_insert_of_mem i.2⟩, ?_, rfl⟩
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, a']
            intro heq
            have h1 : i.1 = a := congrArg Subtype.val heq
            exact has (h1 ▸ i.2)
          · intro x hx
            have hne : x.1 ≠ a := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
            simp [hne]
        rw [herase, hq.2.2, hq.1]
    · rintro ⟨⟨p1, p2⟩, μ⟩ hq1 ⟨⟨q1, q2⟩, ν⟩ hq2 heq
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter] at hq1 hq2
      have hp1 : p1 = q1 := by
        have := congrFun heq ⟨a, Finset.mem_insert_self a s⟩
        simpa using this
      have hp2 : p2 = q2 := by omega
      have hμν : μ = ν := by
        ext i
        have hne : i.1 ≠ a := fun h => has (h ▸ i.2)
        have := congrFun heq ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        simpa [hne] using this
      subst hp1; subst hp2; subst hμν; rfl
    · intro ν hν
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hν
      let a' : ↥(insert a s) := ⟨a, Finset.mem_insert_self a s⟩
      let p1 := ν a'
      let μ : s → ℕ := fun i => ν ⟨i.1, Finset.mem_insert_of_mem i.2⟩
      let p2 := ∑ i : s, μ i
      have hsum : p1 + p2 = n := by
        rw [← hν.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ a')]
        congr 1
        symm
        refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left
            (fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h))⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x1 _ x2 _ heq
          exact Subtype.ext (congrArg (fun z : s => z.1) heq)
        · intro i _
          refine ⟨⟨i.1, Finset.mem_insert_of_mem i.2⟩, ?_, rfl⟩
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, a']
          intro heq
          have h1 : i.1 = a := congrArg Subtype.val heq
          exact has (h1 ▸ i.2)
        · intro x _; rfl
      refine ⟨⟨(p1, p2), μ⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
          Fintype.mem_piFinset, Finset.mem_range]
        refine ⟨hsum, ⟨fun i => ?_, rfl⟩⟩
        have hle : μ i ≤ p2 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      · ext x
        by_cases hx : x.1 = a
        · simp only [hx, ↓reduceDIte, p1, a']
          congr 1; exact Subtype.ext hx.symm
        · simp only [hx, ↓reduceDIte, μ]
    · rintro ⟨⟨p1, p2⟩, μ⟩ _
      let a' : ↥(insert a s) := ⟨a, Finset.mem_insert_self a s⟩
      symm
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a')]
      simp only [a', ↓reduceDIte]
      congr 1
      refine Finset.prod_bij (fun x hx => ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left
          (fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h))⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x1 _ x2 _ heq
        exact Subtype.ext (congrArg (fun z : s => z.1) heq)
      · intro i _
        refine ⟨⟨i.1, Finset.mem_insert_of_mem i.2⟩, ?_, rfl⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro heq
        have h1 : i.1 = a := congrArg Subtype.val heq
        exact has (h1 ▸ i.2)
      · intro x hx
        have hne : x.1 ≠ a := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
        simp [hne]

private lemma coeff_pow_eq (f : PowerSeries ℤ) (k n : ℕ) :
    PowerSeries.coeff n (f ^ k) =
      ∑ c ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (n + 1)).filter
        (fun c => ∑ i : Fin k, c i = n), ∏ i : Fin k, PowerSeries.coeff (c i) f := by
  have hpow : f ^ k = ∏ _i : Fin k, f := by simp
  rw [hpow, coeff_finset_prod_eq]
  refine Finset.sum_bij (fun μ _ i => μ ⟨i, Finset.mem_univ i⟩) ?_ ?_ ?_ ?_
  · intro μ hμ
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hμ ⊢
    refine ⟨fun i => hμ.1 ⟨i, Finset.mem_univ i⟩, ?_⟩
    rw [← hμ.2]
    exact (Finset.sum_coe_sort (s := (Finset.univ : Finset (Fin k))) (fun i => μ ⟨i, Finset.mem_univ i⟩)).symm
  · intro μ1 _ μ2 _ heq
    ext ⟨i, hi⟩
    exact congrFun heq i
  · intro c hc
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hc
    refine ⟨fun x => c x.1, ?_, rfl⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun x => hc.1 x.1, ?_⟩
    rw [← hc.2]
    exact Finset.sum_coe_sort (s := (Finset.univ : Finset (Fin k))) c
  · intro μ _
    exact Finset.prod_coe_sort (s := (Finset.univ : Finset (Fin k)))
      (fun i => PowerSeries.coeff (μ ⟨i, Finset.mem_univ i⟩) f)

private lemma Mk_eq_coeff_M1Series_pow (k N : ℕ) :
    Mk k N = PowerSeries.coeff N (M1Series ^ k) := by
  rw [coeff_pow_eq]
  unfold Mk
  refine Finset.sum_congr rfl fun c _ => Finset.prod_congr rfl fun i _ => ?_
  rw [coeff_M1Series]

/-- Largest-part expansion of `M1` up to degree `N`. -/
private def partSeries (N : ℕ) : PowerSeries ℤ :=
  1 + ∑ L ∈ Finset.Icc 1 N,
    (2 * (PowerSeries.X : PowerSeries ℤ) ^ L * invOneSubX L) *
      ∏ j ∈ Finset.Ioo 0 L, (3 * (PowerSeries.X : PowerSeries ℤ) ^ j - 1) * invOneSubX j

private lemma coeff_three_X_sub_one_mul_inv {j m : ℕ} (hj : 1 ≤ j) :
    PowerSeries.coeff m ((3 * (PowerSeries.X : PowerSeries ℤ) ^ j - 1) * invOneSubX j) =
      if m = 0 then -1 else if j ∣ m then 2 else 0 := by
  have heq : (3 * (PowerSeries.X : PowerSeries ℤ) ^ j - 1) * invOneSubX j =
      -1 + 2 * ((PowerSeries.X : PowerSeries ℤ) ^ j * invOneSubX j) := by
    have h1 := one_sub_X_pow_mul_inv hj
    calc (3 * (PowerSeries.X : PowerSeries ℤ) ^ j - 1) * invOneSubX j
        = -(1 - (PowerSeries.X : PowerSeries ℤ) ^ j) * invOneSubX j +
            2 * ((PowerSeries.X : PowerSeries ℤ) ^ j * invOneSubX j) := by ring
      _ = -((1 - (PowerSeries.X : PowerSeries ℤ) ^ j) * invOneSubX j) +
            2 * ((PowerSeries.X : PowerSeries ℤ) ^ j * invOneSubX j) := by ring
      _ = -1 + 2 * ((PowerSeries.X : PowerSeries ℤ) ^ j * invOneSubX j) := by rw [h1]
  rw [heq, map_add, map_neg, PowerSeries.coeff_one,
    show PowerSeries.coeff m (2 * ((PowerSeries.X : PowerSeries ℤ) ^ j * invOneSubX j)) =
      2 * PowerSeries.coeff m ((PowerSeries.X : PowerSeries ℤ) ^ j * invOneSubX j) by
        rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 by rfl, PowerSeries.coeff_C_mul]]
  rw [coeff_X_pow_mul_invOneSubX hj]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · simp only [hm0, ↓reduceIte, neg_zero, zero_add]
    have hm1 : 1 ≤ m := by omega
    simp [hm1]

private lemma eqMod_M1Series_partSeries (N : ℕ) : eqMod N M1Series (partSeries N) := by
  intro n hn
  rw [coeff_M1Series]
  unfold partSeries
  rw [map_add, PowerSeries.coeff_one, map_sum]
  by_cases hn0 : n = 0
  · subst hn0
    rw [ite_eq_left rfl, M1_zero]
    symm
    have hzero : ∑ L ∈ Finset.Icc 1 N,
        PowerSeries.coeff 0 ((2 * (PowerSeries.X : PowerSeries ℤ) ^ L * invOneSubX L) *
          ∏ j ∈ Finset.Ioo 0 L, (3 * (PowerSeries.X : PowerSeries ℤ) ^ j - 1) * invOneSubX j) = 0 := by
      refine Finset.sum_eq_zero fun L hL => ?_
      rw [Finset.mem_Icc] at hL
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul, map_mul, map_pow,
        PowerSeries.constantCoeff_X, zero_pow (by omega)]
      ring
    rw [hzero, add_zero]
  · rw [ite_eq_right hn0, zero_add, M1_eq_sum_two_pow]
    -- Partition `Nat.Partition n` by largest part `L = π.parts.toFinset.sup id ∈ Icc 1 N`
    have hsup_mem : ∀ π : Nat.Partition n, π.parts.toFinset.sup id ∈ Finset.Icc 1 N := by
      intro π
      rw [Finset.mem_Icc]
      have hne : π.parts ≠ 0 := fun h => by have := π.parts_sum; rw [h] at this; simp at this; omega
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have hx_pos : 1 ≤ x := π.parts_pos hx
      have hx_mem : x ∈ π.parts.toFinset := Multiset.mem_toFinset.mpr hx
      have hx_le : x ≤ π.parts.toFinset.sup id := Finset.le_sup (f := id) hx_mem
      have hsup_le : π.parts.toFinset.sup id ≤ n := by
        rw [Finset.sup_le_iff]
        intro y hy
        have hy' := Multiset.mem_toFinset.mp hy
        have := Multiset.le_sum_of_mem hy'
        rw [π.parts_sum] at this
        exact this
      exact ⟨by omega, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to (fun π _ => hsup_mem π)]
    refine Finset.sum_congr rfl fun L hL => ?_
    rw [Finset.mem_Icc] at hL
    -- Rewrite the L-th product as a single product over Icc 1 L
    let gL : ℕ → PowerSeries ℤ := fun j =>
      if j = L then 2 * (PowerSeries.X : PowerSeries ℤ) ^ L * invOneSubX L
      else (3 * (PowerSeries.X : PowerSeries ℤ) ^ j - 1) * invOneSubX j
    have hprod_eq : (2 * (PowerSeries.X : PowerSeries ℤ) ^ L * invOneSubX L) *
        ∏ j ∈ Finset.Ioo 0 L, (3 * (PowerSeries.X : PowerSeries ℤ) ^ j - 1) * invOneSubX j =
        ∏ j ∈ Finset.Icc 1 L, gL j := by
      have hins : Finset.Icc 1 L = insert L (Finset.Ioo 0 L) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
      have hnot : L ∉ Finset.Ioo 0 L := by simp
      rw [hins, Finset.prod_insert hnot]
      dsimp only [gL]
      rw [ite_eq_left rfl]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_Ioo] at hj
      rw [ite_eq_right (by omega)]
    rw [hprod_eq, coeff_finset_prod_eq]
    -- Restrict the sum over μ to nonzero terms (where every j ∣ μ j and μ L ≥ 1)
    set S_μ := ((Fintype.piFinset fun _ : Finset.Icc 1 L => Finset.range (n + 1)).filter
      (fun μ => ∑ j : Finset.Icc 1 L, μ j = n))
    set S_nz := S_μ.filter (fun μ => (∀ j : Finset.Icc 1 L, j.1 ∣ μ j) ∧
      1 ≤ μ ⟨L, Finset.mem_Icc.mpr ⟨hL.1, le_rfl⟩⟩)
    have hsum_restrict : ∑ μ ∈ S_μ, ∏ j : Finset.Icc 1 L, PowerSeries.coeff (μ j) (gL j.1) =
        ∑ μ ∈ S_nz, ∏ j : Finset.Icc 1 L, PowerSeries.coeff (μ j) (gL j.1) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro μ hμ hnot
      simp only [S_nz, Finset.mem_filter, not_and] at hnot
      apply Finset.prod_eq_zero_iff.mpr
      by_cases hdvd_all : ∀ j : Finset.Icc 1 L, j.1 ∣ μ j
      · have hL0 : ¬ (1 ≤ μ ⟨L, Finset.mem_Icc.mpr ⟨hL.1, le_rfl⟩⟩) := hnot hμ hdvd_all
        refine ⟨⟨L, Finset.mem_Icc.mpr ⟨hL.1, le_rfl⟩⟩, Finset.mem_univ _, ?_⟩
        dsimp only [gL]
        rw [ite_eq_left rfl, show (2 : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ L * invOneSubX L =
          PowerSeries.C 2 * ((PowerSeries.X : PowerSeries ℤ) ^ L * invOneSubX L) by
            simp [mul_assoc]]
        rw [PowerSeries.coeff_C_mul, coeff_X_pow_mul_invOneSubX hL.1]
        rw [ite_eq_right (by omega), mul_zero]
      · push Not at hdvd_all
        obtain ⟨j, hjnd⟩ := hdvd_all
        refine ⟨j, Finset.mem_univ _, ?_⟩
        have hj1 : 1 ≤ j.1 := (Finset.mem_Icc.mp j.2).1
        dsimp only [gL]
        by_cases hjL : j.1 = L
        · rw [ite_eq_left hjL, show (2 : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ L * invOneSubX L =
            PowerSeries.C 2 * ((PowerSeries.X : PowerSeries ℤ) ^ L * invOneSubX L) by
              simp [mul_assoc]]
          rw [PowerSeries.coeff_C_mul, coeff_X_pow_mul_invOneSubX hL.1]
          rw [ite_eq_right (fun h : 1 ≤ μ j ∧ L ∣ μ j => hjnd (hjL.symm ▸ h.2)), mul_zero]
        · rw [ite_eq_right hjL, coeff_three_X_sub_one_mul_inv hj1]
          have hnz : μ j ≠ 0 := fun h0 => hjnd (h0 ▸ dvd_zero _)
          rw [ite_eq_right hnz, ite_eq_right hjnd]
    rw [hsum_restrict]
    -- Bijection between partitions π of n with max part L and μ ∈ S_nz!
    refine Finset.sum_bij (fun π _ => fun j : Finset.Icc 1 L => j.1 * π.parts.count j.1)
      ?_ ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      simp only [S_nz, S_μ, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      have hle_L : ∀ x ∈ π.parts, x ∈ Finset.Icc 1 L := by
        intro x hx
        rw [Finset.mem_Icc]
        exact ⟨π.parts_pos hx, hπ ▸ Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hx)⟩
      have hsum_eq : ∑ j : Finset.Icc 1 L, j.1 * π.parts.count j.1 = n := by
        rw [Finset.sum_coe_sort (Finset.Icc 1 L) (fun j => j * π.parts.count j)]
        have hms : π.parts = ∑ j ∈ Finset.Icc 1 L, Multiset.replicate (π.parts.count j) j := by
          ext x
          rw [Multiset.count_sum']
          by_cases hx : x ∈ Finset.Icc 1 L
          · rw [Finset.sum_eq_single x]
            · simp
            · intro b _ hbx; rw [Multiset.count_replicate, ite_eq_right hbx]
            · intro h; exact absurd hx h
          · have hzero : π.parts.count x = 0 :=
              Multiset.count_eq_zero.mpr (fun hmem => hx (hle_L x hmem))
            rw [hzero]
            symm
            refine Finset.sum_eq_zero fun b hb => ?_
            have hbx : b ≠ x := fun h => hx (h ▸ hb)
            rw [Multiset.count_replicate, ite_eq_right hbx]
        have hsum_ms := congrArg Multiset.sum hms
        rw [π.parts_sum, Multiset.sum_sum] at hsum_ms
        calc ∑ i ∈ Finset.Icc 1 L, i * π.parts.count i
            = ∑ x ∈ Finset.Icc 1 L, (Multiset.replicate (π.parts.count x) x).sum := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
          _ = n := hsum_ms.symm
      refine ⟨⟨fun j => ?_, hsum_eq⟩, fun j => dvd_mul_right j.1 _, ?_⟩
      · have hle : j.1 * π.parts.count j.1 ≤ n := by
          calc j.1 * π.parts.count j.1
              ≤ ∑ k : Finset.Icc 1 L, k.1 * π.parts.count k.1 :=
                Finset.single_le_sum (f := fun k : Finset.Icc 1 L => k.1 * π.parts.count k.1)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            _ = n := hsum_eq
        omega
      · have hLmem : L ∈ π.parts := by
          have hne_fin : π.parts.toFinset.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            rw [hempty] at hπ; simp at hπ; omega
          obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup _ hne_fin id
          rw [hπ] at hmeq
          exact Multiset.mem_toFinset.mp (hmeq ▸ hm)
        have hc : 1 ≤ π.parts.count L := Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr hLmem)
        nlinarith [hL.1]
    · intro π1 hπ1 π2 hπ2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ1 hπ2
      ext x
      by_cases hx : x ∈ Finset.Icc 1 L
      · have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
        have h := congrFun heq ⟨x, hx⟩
        dsimp only at h
        exact Nat.eq_of_mul_eq_mul_left (by omega) h
      · have h1 : π1.parts.count x = 0 := Multiset.count_eq_zero.mpr fun hmem => hx <|
          Finset.mem_Icc.mpr ⟨π1.parts_pos hmem, hπ1 ▸ Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hmem)⟩
        have h2 : π2.parts.count x = 0 := Multiset.count_eq_zero.mpr fun hmem => hx <|
          Finset.mem_Icc.mpr ⟨π2.parts_pos hmem, hπ2 ▸ Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hmem)⟩
        rw [h1, h2]
    · intro μ hμ
      simp only [S_nz, S_μ, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hμ
      let ms : Multiset ℕ := ∑ j : Finset.Icc 1 L, Multiset.replicate (μ j / j.1) j.1
      have hms_pos : ∀ x ∈ ms, 0 < x := by
        intro x hx
        rw [Multiset.mem_sum] at hx
        obtain ⟨j, _, hxj⟩ := hx
        rw [Multiset.mem_replicate] at hxj
        have := (Finset.mem_Icc.mp j.2).1
        omega
      have hms_sum : ms.sum = n := by
        rw [Multiset.sum_sum, ← hμ.1.2]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
        exact Nat.mul_div_cancel' (hμ.2.1 j)
      let π : Nat.Partition n := ⟨ms, fun {x} hx => hms_pos x hx, hms_sum⟩
      have hcount : ∀ j : Finset.Icc 1 L, π.parts.count j.1 = μ j / j.1 := by
        intro j
        change ms.count j.1 = μ j / j.1
        rw [Multiset.count_sum']
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          have hne : k.1 ≠ j.1 := fun h => hkj (Subtype.ext h)
          rw [Multiset.count_replicate, ite_eq_right hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hsup : π.parts.toFinset.sup id = L := by
        apply le_antisymm
        · rw [Finset.sup_le_iff]
          intro x hx
          have hx' := Multiset.mem_toFinset.mp hx
          change x ∈ ms at hx'
          rw [Multiset.mem_sum] at hx'
          obtain ⟨j, _, hxj⟩ := hx'
          rw [Multiset.mem_replicate] at hxj
          rw [hxj.2]
          exact (Finset.mem_Icc.mp j.2).2
        · apply Finset.le_sup (f := id)
          rw [Multiset.mem_toFinset]
          rw [← Multiset.count_pos, hcount ⟨L, Finset.mem_Icc.mpr ⟨hL.1, le_rfl⟩⟩]
          have hdL := hμ.2.1 ⟨L, Finset.mem_Icc.mpr ⟨hL.1, le_rfl⟩⟩
          have hposL := hμ.2.2
          rcases hdL with ⟨q, hq⟩
          dsimp only at hq
          rw [hq, Nat.mul_div_cancel_left _ (by omega)]
          by_contra h0; have : q = 0 := by omega
          subst this; simp at hq; omega
      refine ⟨π, ?_, ?_⟩
      · simp [hsup]
      · ext j
        rw [hcount j]
        exact Nat.mul_div_cancel' (hμ.2.1 j)
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      -- Evaluate the product of coefficients = 2^(toFinset.card) * (-1)^(missingCount π)
      have hsub : π.parts.toFinset ⊆ Finset.Icc 1 L := by
        intro x hx
        have hx' := Multiset.mem_toFinset.mp hx
        exact Finset.mem_Icc.mpr ⟨π.parts_pos hx', hπ ▸ Finset.le_sup (f := id) hx⟩
      have hLmem : L ∈ π.parts := by
        have hne_fin : π.parts.toFinset.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [hempty] at hπ; simp at hπ; omega
        obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup _ hne_fin id
        rw [hπ] at hmeq
        exact Multiset.mem_toFinset.mp (hmeq ▸ hm)
      have hterm : ∀ j : Finset.Icc 1 L,
          PowerSeries.coeff (j.1 * π.parts.count j.1) (gL j.1) =
            if j.1 ∈ π.parts then (2 : ℤ) else -1 := by
        intro j
        have hj1 : 1 ≤ j.1 := (Finset.mem_Icc.mp j.2).1
        dsimp only [gL]
        by_cases hjL : j.1 = L
        · rw [ite_eq_left hjL, ite_eq_left (by rwa [hjL])]
          rw [show (2 : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ L * invOneSubX L =
            PowerSeries.C 2 * ((PowerSeries.X : PowerSeries ℤ) ^ L * invOneSubX L) by
              simp [mul_assoc]]
          rw [PowerSeries.coeff_C_mul, coeff_X_pow_mul_invOneSubX hL.1]
          have hc : 1 ≤ π.parts.count L := Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr hLmem)
          rw [hjL, ite_eq_left ⟨by nlinarith [hL.1], dvd_mul_right L _⟩, mul_one]
        · rw [ite_eq_right hjL, coeff_three_X_sub_one_mul_inv hj1]
          by_cases hmem : j.1 ∈ π.parts
          · rw [ite_eq_left hmem]
            have hc : 1 ≤ π.parts.count j.1 := Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr hmem)
            have hnz : j.1 * π.parts.count j.1 ≠ 0 := by nlinarith
            rw [ite_eq_right hnz, ite_eq_left (dvd_mul_right j.1 _)]
          · rw [ite_eq_right hmem]
            have hc : π.parts.count j.1 = 0 := Multiset.count_eq_zero.mpr hmem
            rw [hc, mul_zero, ite_eq_left rfl]
      rw [Finset.prod_congr rfl fun j _ => hterm j]
      rw [Finset.prod_coe_sort (Finset.Icc 1 L) (fun j => if j ∈ π.parts then (2 : ℤ) else -1)]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      congr 1
      · congr 2
        ext x
        simp only [Finset.mem_filter, Multiset.mem_toFinset]
        exact ⟨fun h => ⟨hsub (Multiset.mem_toFinset.mpr h), h⟩, fun h => h.2⟩
      · unfold missingCount
        rw [hπ]
        congr 2
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]
        constructor
        · rintro ⟨⟨h1, h2⟩, hnot⟩
          exact ⟨⟨by omega, by omega⟩, hnot⟩
        · rintro ⟨⟨h1, h2⟩, hnot⟩
          have hne : x ≠ L := fun h => hnot (h ▸ hLmem)
          exact ⟨⟨by omega, by omega⟩, hnot⟩

/-! ### Finite Cauchy `q`-binomial identity in `PowerSeries (PowerSeries ℤ)` -/

private def prodBES (N : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.Icc 1 N, (1 + 3 * (PowerSeries.X : PowerSeries ℤ) ^ j) * invOneAddX j

private abbrev QSeries := PowerSeries ℤ
private abbrev ZSeries := PowerSeries QSeries

private def shiftZ (F : ZSeries) : ZSeries :=
  PowerSeries.mk fun L => (PowerSeries.X : QSeries) ^ L * PowerSeries.coeff L F

private lemma coeff_shiftZ (F : ZSeries) (L : ℕ) :
    PowerSeries.coeff L (shiftZ F) = (PowerSeries.X : QSeries) ^ L * PowerSeries.coeff L F :=
  PowerSeries.coeff_mk L _

private lemma shiftZ_mul (F G : ZSeries) : shiftZ (F * G) = shiftZ F * shiftZ G := by
  apply PowerSeries.ext; intro L
  rw [coeff_shiftZ, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [coeff_shiftZ, coeff_shiftZ]
  have hsum := Finset.mem_antidiagonal.mp hp
  rw [← hsum, pow_add]
  ring

private lemma shiftZ_one : shiftZ 1 = 1 := by
  apply PowerSeries.ext; intro L
  rw [coeff_shiftZ, PowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

private lemma shiftZ_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ZSeries) :
    shiftZ (∏ i ∈ s, f i) = ∏ i ∈ s, shiftZ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [shiftZ_one]
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, shiftZ_mul, ih]

private def invOneAddQZ (j : ℕ) : ZSeries :=
  PowerSeries.mk fun k => (-(PowerSeries.X : QSeries) ^ j) ^ k

private lemma one_add_QZ_mul_inv (j : ℕ) :
    (1 + PowerSeries.C ((PowerSeries.X : QSeries) ^ j) * (PowerSeries.X : ZSeries)) *
      invOneAddQZ j = 1 := by
  apply PowerSeries.ext; intro k
  rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, mul_zero, add_zero]
    simp [invOneAddQZ]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, invOneAddQZ, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ']
    ring

private def facZ (j : ℕ) : ZSeries :=
  (1 + PowerSeries.C (3 * (PowerSeries.X : QSeries) ^ j) * (PowerSeries.X : ZSeries)) *
    invOneAddQZ j

private lemma shiftZ_facZ (j : ℕ) : shiftZ (facZ j) = facZ (j + 1) := by
  unfold facZ
  rw [shiftZ_mul]
  congr 1
  · apply PowerSeries.ext; intro k
    rw [coeff_shiftZ, map_add, map_add, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero =>
        rw [PowerSeries.coeff_X, ite_eq_left rfl, mul_one, mul_one,
          ite_eq_right (by decide), zero_add, zero_add, pow_one, pow_succ']
        ring
      | succ k =>
        rw [PowerSeries.coeff_X, ite_eq_right (by omega), ite_eq_right (by omega)]
        ring
  · apply PowerSeries.ext; intro k
    rw [coeff_shiftZ, invOneAddQZ, invOneAddQZ, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rw [← mul_pow]
    congr 1
    rw [pow_succ']
    ring

/-- Order condition: `q^k` divides the `z^k` coefficient of `F`. -/
private def hasQOrd (F : ZSeries) : Prop :=
  ∀ k n, n < k → PowerSeries.coeff n (PowerSeries.coeff k F) = 0

private lemma hasQOrd_one : hasQOrd 1 := by
  intro k n hn
  rw [PowerSeries.coeff_one]
  have hk : k ≠ 0 := by omega
  simp [hk]

private lemma hasQOrd_mul {F G : ZSeries} (hF : hasQOrd F) (hG : hasQOrd G) : hasQOrd (F * G) := by
  intro k n hn
  rw [PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp_sum := Finset.mem_antidiagonal.mp hp
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hq_sum := Finset.mem_antidiagonal.mp hq
  by_cases h1 : q.1 < p.1
  · rw [hF p.1 q.1 h1, zero_mul]
  · have h2 : q.2 < p.2 := by omega
    rw [hG p.2 q.2 h2, mul_zero]

private lemma hasQOrd_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ZSeries)
    (hf : ∀ i ∈ s, hasQOrd (f i)) : hasQOrd (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hasQOrd_one
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    exact hasQOrd_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hasQOrd_facZ {j : ℕ} (hj : 1 ≤ j) : hasQOrd (facZ j) := by
  unfold facZ
  apply hasQOrd_mul
  · intro k n hn
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        have hn0 : n = 0 := by omega
        subst hn0
        rw [map_add, PowerSeries.coeff_one, ite_eq_right (by decide), zero_add,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_left rfl, mul_one,
          PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
          PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero]
      | succ k =>
        rw [map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (by omega), mul_zero, map_zero]
  · intro k n hn
    rw [invOneAddQZ, PowerSeries.coeff_mk]
    have hpow : (-(PowerSeries.X : QSeries) ^ j) ^ k =
        PowerSeries.C ((-1 : ℤ) ^ k) * (PowerSeries.X : QSeries) ^ (j * k) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
      simp [map_pow]
    rw [hpow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rw [ite_eq_right (by nlinarith), mul_zero]

private def evalOneTrunc (N : ℕ) (F : ZSeries) : QSeries :=
  ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff k F

private lemma evalOneTrunc_one (N : ℕ) : evalOneTrunc N 1 = 1 := by
  unfold evalOneTrunc
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [PowerSeries.coeff_one, hk]
  · intro h; simp at h

private lemma eqMod_evalOneTrunc_mul (N : ℕ) {F G : ZSeries} (hF : hasQOrd F) (hG : hasQOrd G) :
    eqMod N (evalOneTrunc N (F * G)) (evalOneTrunc N F * evalOneTrunc N G) := by
  intro n hn
  unfold evalOneTrunc
  rw [map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]
  -- Left side: ∑ k ∈ range (N+1), ∑ p ∈ antidiagonal k, coeff n (coeff p.1 F * coeff p.2 G)
  have hlhs : ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff n (PowerSeries.coeff k (F * G)) =
      ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 + p.2 ≤ N),
        PowerSeries.coeff n (PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G) := by
    have hstep : ∀ k ∈ Finset.range (N + 1),
        PowerSeries.coeff n (PowerSeries.coeff k (F * G)) =
        ∑ p ∈ Finset.antidiagonal k, PowerSeries.coeff n (PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G) := by
      intro k _
      rw [PowerSeries.coeff_mul, map_sum]
    rw [Finset.sum_congr rfl hstep, Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ => q.2) ?_ ?_ ?_ ?_
    · rintro ⟨k, ⟨a, b⟩⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal,
        Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨k1, p1⟩ hq1 ⟨k2, p2⟩ hq2 heq
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hq1 hq2
      dsimp only at heq hq1 hq2
      subst heq
      have : k1 = k2 := by omega
      subst this; rfl
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨a + b, (a, b)⟩, ?_, rfl⟩
      simp [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal, hp.2]
    · intro _ _; rfl
  rw [hlhs, ← Finset.sum_product']
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  rintro ⟨a, b⟩ _ hnot
  simp only [Finset.mem_filter, not_and] at hnot
  have hgt : N < a + b := by
    have : ¬ (a + b ≤ N) := fun h => hnot (by assumption) h
    omega
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hq_sum := Finset.mem_antidiagonal.mp hq
  by_cases h1 : q.1 < a
  · rw [hF a q.1 h1, zero_mul]
  · have h2 : q.2 < b := by omega
    rw [hG b q.2 h2, mul_zero]

private lemma eqMod_evalOneTrunc_prod {ι : Type*} [DecidableEq ι] (N : ℕ) (s : Finset ι)
    (f : ι → ZSeries) (hf : ∀ i ∈ s, hasQOrd (f i)) :
    eqMod N (evalOneTrunc N (∏ i ∈ s, f i)) (∏ i ∈ s, evalOneTrunc N (f i)) := by
  induction s using Finset.induction_on with
  | empty => simp [evalOneTrunc_one, eqMod_refl]
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := hasQOrd_prod s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact eqMod_trans (eqMod_evalOneTrunc_mul N ha hs)
      (eqMod_mul (eqMod_refl N _) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma eqMod_evalOneTrunc_facZ (N : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    eqMod N (evalOneTrunc N (facZ j))
      ((1 + 3 * (PowerSeries.X : QSeries) ^ j) * invOneAddX j) := by
  unfold facZ
  have h1 : hasQOrd (1 + PowerSeries.C (3 * (PowerSeries.X : QSeries) ^ j) * (PowerSeries.X : ZSeries)) := by
    intro k n hn
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        have hn0 : n = 0 := by omega
        subst hn0
        rw [map_add, PowerSeries.coeff_one, ite_eq_right (by decide), zero_add,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_left rfl, mul_one,
          PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
          PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero]
      | succ k =>
        rw [map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (by omega), mul_zero, map_zero]
  have h2 : hasQOrd (invOneAddQZ j) := by
    intro k n hn
    rw [invOneAddQZ, PowerSeries.coeff_mk]
    have hpow : (-(PowerSeries.X : QSeries) ^ j) ^ k =
        PowerSeries.C ((-1 : ℤ) ^ k) * (PowerSeries.X : QSeries) ^ (j * k) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]; simp [map_pow]
    rw [hpow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (by nlinarith), mul_zero]
  refine eqMod_trans (eqMod_evalOneTrunc_mul N h1 h2) (eqMod_mul ?_ ?_)
  · intro n hn
    unfold evalOneTrunc
    by_cases hN0 : N = 0
    · subst hN0
      have hn0 : n = 0 := by omega
      subst hn0
      simp [PowerSeries.coeff_zero_eq_constantCoeff, zero_pow (by omega : j ≠ 0)]
    · have hsum' : ∑ k ∈ Finset.range (N + 1),
          PowerSeries.coeff k (1 + PowerSeries.C (3 * (PowerSeries.X : QSeries) ^ j) * (PowerSeries.X : ZSeries)) =
          1 + 3 * (PowerSeries.X : QSeries) ^ j := by
        cases N with
        | zero => omega
        | succ N' =>
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have hrest : ∑ k ∈ Finset.range N',
              PowerSeries.coeff (k + 2) (1 + PowerSeries.C (3 * (PowerSeries.X : QSeries) ^ j) * (PowerSeries.X : ZSeries)) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add,
              PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (by omega), mul_zero]
          rw [hrest, zero_add]
          rw [map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_one,
            ite_eq_left rfl, ite_eq_right (by decide), zero_add,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_X, PowerSeries.coeff_X,
            ite_eq_left rfl, ite_eq_right (by decide)]
          ring
      rw [hsum']
  · intro n hn
    unfold evalOneTrunc
    rw [map_sum, invOneAddX, coeff_geomPow]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        PowerSeries.coeff n (PowerSeries.coeff k (invOneAddQZ j)) =
          if n = j * k then (-1 : ℤ) ^ k else 0 := by
      intro k _
      rw [invOneAddQZ, PowerSeries.coeff_mk]
      have hpow : (-(PowerSeries.X : QSeries) ^ j) ^ k =
          PowerSeries.C ((-1 : ℤ) ^ k) * (PowerSeries.X : QSeries) ^ (j * k) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]; simp [map_pow]
      rw [hpow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm]
    by_cases hd : j ∣ n
    · rw [ite_eq_left hd]
      have hk_mem : n / j ∈ Finset.range (N + 1) := by
        rw [Finset.mem_range]
        have : n / j ≤ n := Nat.div_le_self n j
        omega
      rw [Finset.sum_eq_single (n / j)]
      · rw [Nat.mul_div_cancel' hd, ite_eq_left rfl]
      · intro k _ hkne
        rw [ite_eq_right]
        intro hmul
        apply hkne
        rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
      · intro h; exact absurd hk_mem h
    · rw [ite_eq_right hd]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ite_eq_right]
      intro hmul
      exact hd ⟨k, hmul⟩

/-- **Finite Cauchy `q`-binomial identity (`w = -1`)**: `eqMod N (partSeries N) (prodBES N)`. -/
private lemma eqMod_partSeries_prodBES (N : ℕ) : eqMod N (partSeries N) (prodBES N) := by
  let G : ZSeries := ∏ j ∈ Finset.Icc 1 N, facZ j
  have hG_ord : hasQOrd G := hasQOrd_prod _ _ fun j hj => hasQOrd_facZ (Finset.mem_Icc.mp hj).1
  -- Functional equation for G:
  -- (1 + C q * z) * (1 + C (3 * q^(N+1)) * z) * G = (1 + C (3 * q) * z) * (1 + C (q^(N+1)) * z) * shiftZ G
  have hfunc :
      (1 + PowerSeries.C (PowerSeries.X : QSeries) * (PowerSeries.X : ZSeries)) *
        (1 + PowerSeries.C (3 * (PowerSeries.X : QSeries) ^ (N + 1)) * (PowerSeries.X : ZSeries)) * G =
      (1 + PowerSeries.C (3 * (PowerSeries.X : QSeries)) * (PowerSeries.X : ZSeries)) *
        (1 + PowerSeries.C ((PowerSeries.X : QSeries) ^ (N + 1)) * (PowerSeries.X : ZSeries)) * shiftZ G := by
    have hshift : shiftZ G = ∏ j ∈ Finset.Icc 2 (N + 1), facZ j := by
      dsimp only [G]
      rw [shiftZ_prod]
      refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro _ _ _ _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _; exact shiftZ_facZ j
    by_cases hN0 : N = 0
    · subst hN0
      have hG1 : G = 1 := by simp [G]
      rw [hG1, shiftZ_one]
      simp [mul_comm]
    · have hN1 : 1 ≤ N := by omega
      have hG_split : G = facZ 1 * ∏ j ∈ Finset.Icc 2 N, facZ j := by
        dsimp only [G]
        have hins : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.prod_insert (by simp)]
      have hSG_split : shiftZ G = facZ (N + 1) * ∏ j ∈ Finset.Icc 2 N, facZ j := by
        rw [hshift]
        have hins : Finset.Icc 2 (N + 1) = insert (N + 1) (Finset.Icc 2 N) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.prod_insert (by simp)]
      rw [hSG_split, hG_split]
      suffices hcore :
          (1 + PowerSeries.C (PowerSeries.X : QSeries) * (PowerSeries.X : ZSeries)) *
            (1 + PowerSeries.C (3 * (PowerSeries.X : QSeries) ^ (N + 1)) * (PowerSeries.X : ZSeries)) * facZ 1 =
          (1 + PowerSeries.C (3 * (PowerSeries.X : QSeries)) * (PowerSeries.X : ZSeries)) *
            (1 + PowerSeries.C ((PowerSeries.X : QSeries) ^ (N + 1)) * (PowerSeries.X : ZSeries)) * facZ (N + 1) by
        calc _ = ((1 + PowerSeries.C (PowerSeries.X : QSeries) * (PowerSeries.X : ZSeries)) *
              (1 + PowerSeries.C (3 * (PowerSeries.X : QSeries) ^ (N + 1)) * (PowerSeries.X : ZSeries)) * facZ 1) *
              ∏ j ∈ Finset.Icc 2 N, facZ j := by ring
          _ = _ := by rw [hcore]; ring
      unfold facZ
      have h1 := one_add_QZ_mul_inv 1
      have h2 := one_add_QZ_mul_inv (N + 1)
      simp only [pow_one] at h1 ⊢
      calc (1 + PowerSeries.C (PowerSeries.X : QSeries) * (PowerSeries.X : ZSeries)) *
            (1 + PowerSeries.C (3 * (PowerSeries.X : QSeries) ^ (N + 1)) * (PowerSeries.X : ZSeries)) *
            ((1 + PowerSeries.C (3 * (PowerSeries.X : QSeries)) * (PowerSeries.X : ZSeries)) * invOneAddQZ 1)
          = (1 + PowerSeries.C (3 * (PowerSeries.X : QSeries)) * (PowerSeries.X : ZSeries)) *
            (1 + PowerSeries.C (3 * (PowerSeries.X : QSeries) ^ (N + 1)) * (PowerSeries.X : ZSeries)) *
            ((1 + PowerSeries.C (PowerSeries.X : QSeries) * (PowerSeries.X : ZSeries)) * invOneAddQZ 1) := by ring
        _ = (1 + PowerSeries.C (3 * (PowerSeries.X : QSeries)) * (PowerSeries.X : ZSeries)) *
            (1 + PowerSeries.C (3 * (PowerSeries.X : QSeries) ^ (N + 1)) * (PowerSeries.X : ZSeries)) * 1 := by rw [h1]
        _ = (1 + PowerSeries.C (3 * (PowerSeries.X : QSeries)) * (PowerSeries.X : ZSeries)) *
            (1 + PowerSeries.C (3 * (PowerSeries.X : QSeries) ^ (N + 1)) * (PowerSeries.X : ZSeries)) *
            ((1 + PowerSeries.C ((PowerSeries.X : QSeries) ^ (N + 1)) * (PowerSeries.X : ZSeries)) * invOneAddQZ (N + 1)) := by
              rw [h2]
        _ = _ := by ring
  -- Extract the recurrence for c L = coeff L G modulo q^(N+1)
  have hc_rec : ∀ L : ℕ, 1 ≤ L →
      eqMod N ((1 - (PowerSeries.X : QSeries) ^ L) * PowerSeries.coeff L G)
        ((PowerSeries.X : QSeries) * (3 * (PowerSeries.X : QSeries) ^ (L - 1) - 1) *
          PowerSeries.coeff (L - 1) G) := by
    intro L hL
    have hcoeff := congrArg (PowerSeries.coeff L) hfunc
    -- Helper: coeff L ((1 + C a * z) * (1 + C b * z) * F) = F_L + (a + b) F_{L-1} + a*b*F_{L-2}
    have hexpand : ∀ (a b : QSeries) (F : ZSeries),
        PowerSeries.coeff L ((1 + PowerSeries.C a * (PowerSeries.X : ZSeries)) *
          (1 + PowerSeries.C b * (PowerSeries.X : ZSeries)) * F) =
        PowerSeries.coeff L F + (a + b) * PowerSeries.coeff (L - 1) F +
          (if 2 ≤ L then a * b * PowerSeries.coeff (L - 2) F else 0) := by
      intro a b F
      have hmul : (1 + PowerSeries.C a * (PowerSeries.X : ZSeries)) *
          (1 + PowerSeries.C b * (PowerSeries.X : ZSeries)) * F =
          F + PowerSeries.C (a + b) * ((PowerSeries.X : ZSeries) * F) +
            PowerSeries.C (a * b) * ((PowerSeries.X : ZSeries) ^ 2 * F) := by
        simp only [map_add, map_mul, sq]; ring
      rw [hmul, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul']
      have hX : PowerSeries.coeff L ((PowerSeries.X : ZSeries) * F) = PowerSeries.coeff (L - 1) F := by
        cases L with
        | zero => omega
        | succ L' => simp
      rw [hX]
      split_ifs <;> ring
    rw [hexpand, hexpand] at hcoeff
    -- In hcoeff, every term with q^(N+1) vanishes under eqMod N!
    have hkill : ∀ (f : QSeries), eqMod N ((PowerSeries.X : QSeries) ^ (N + 1) * f) 0 :=
      fun f => eqMod_X_pow_mul_zero (by omega) f
    have hL_lhs : eqMod N
        (PowerSeries.coeff L G +
          ((PowerSeries.X : QSeries) + 3 * (PowerSeries.X : QSeries) ^ (N + 1)) * PowerSeries.coeff (L - 1) G +
          (if 2 ≤ L then (PowerSeries.X : QSeries) * (3 * (PowerSeries.X : QSeries) ^ (N + 1)) * PowerSeries.coeff (L - 2) G else 0))
        (PowerSeries.coeff L G + (PowerSeries.X : QSeries) * PowerSeries.coeff (L - 1) G) := by
      intro n hn
      have h1 : PowerSeries.coeff n ((PowerSeries.X : QSeries) ^ (N + 1) * (3 * PowerSeries.coeff (L - 1) G)) = 0 :=
        hkill _ n hn
      have h2 : PowerSeries.coeff n ((PowerSeries.X : QSeries) ^ (N + 1) * (3 * (PowerSeries.X : QSeries) * PowerSeries.coeff (L - 2) G)) = 0 :=
        hkill _ n hn
      split_ifs
      · have hrew : PowerSeries.coeff L G +
            ((PowerSeries.X : QSeries) + 3 * (PowerSeries.X : QSeries) ^ (N + 1)) * PowerSeries.coeff (L - 1) G +
            (PowerSeries.X : QSeries) * (3 * (PowerSeries.X : QSeries) ^ (N + 1)) * PowerSeries.coeff (L - 2) G =
            (PowerSeries.coeff L G + (PowerSeries.X : QSeries) * PowerSeries.coeff (L - 1) G) +
            (PowerSeries.X : QSeries) ^ (N + 1) * (3 * PowerSeries.coeff (L - 1) G) +
            (PowerSeries.X : QSeries) ^ (N + 1) * (3 * (PowerSeries.X : QSeries) * PowerSeries.coeff (L - 2) G) := by ring
        rw [hrew, map_add, map_add, h1, h2, add_zero, add_zero]
      · have hrew : PowerSeries.coeff L G +
            ((PowerSeries.X : QSeries) + 3 * (PowerSeries.X : QSeries) ^ (N + 1)) * PowerSeries.coeff (L - 1) G + 0 =
            (PowerSeries.coeff L G + (PowerSeries.X : QSeries) * PowerSeries.coeff (L - 1) G) +
            (PowerSeries.X : QSeries) ^ (N + 1) * (3 * PowerSeries.coeff (L - 1) G) := by ring
        rw [hrew, map_add, h1, add_zero]
    have hL_rhs : eqMod N
        (PowerSeries.coeff L (shiftZ G) +
          (3 * (PowerSeries.X : QSeries) + (PowerSeries.X : QSeries) ^ (N + 1)) * PowerSeries.coeff (L - 1) (shiftZ G) +
          (if 2 ≤ L then 3 * (PowerSeries.X : QSeries) * (PowerSeries.X : QSeries) ^ (N + 1) * PowerSeries.coeff (L - 2) (shiftZ G) else 0))
        ((PowerSeries.X : QSeries) ^ L * PowerSeries.coeff L G +
          3 * (PowerSeries.X : QSeries) ^ L * PowerSeries.coeff (L - 1) G) := by
      intro n hn
      have h1 : PowerSeries.coeff n ((PowerSeries.X : QSeries) ^ (N + 1) * PowerSeries.coeff (L - 1) (shiftZ G)) = 0 :=
        hkill _ n hn
      have h2 : PowerSeries.coeff n ((PowerSeries.X : QSeries) ^ (N + 1) * (3 * (PowerSeries.X : QSeries) * PowerSeries.coeff (L - 2) (shiftZ G))) = 0 :=
        hkill _ n hn
      have hqL : (PowerSeries.X : QSeries) * (PowerSeries.X : QSeries) ^ (L - 1) = (PowerSeries.X : QSeries) ^ L := by
        rw [← pow_succ', Nat.sub_add_cancel hL]
      split_ifs
      · have hrew : PowerSeries.coeff L (shiftZ G) +
            (3 * (PowerSeries.X : QSeries) + (PowerSeries.X : QSeries) ^ (N + 1)) * PowerSeries.coeff (L - 1) (shiftZ G) +
            3 * (PowerSeries.X : QSeries) * (PowerSeries.X : QSeries) ^ (N + 1) * PowerSeries.coeff (L - 2) (shiftZ G) =
            ((PowerSeries.X : QSeries) ^ L * PowerSeries.coeff L G +
              3 * (PowerSeries.X : QSeries) ^ L * PowerSeries.coeff (L - 1) G) +
            (PowerSeries.X : QSeries) ^ (N + 1) * PowerSeries.coeff (L - 1) (shiftZ G) +
            (PowerSeries.X : QSeries) ^ (N + 1) * (3 * (PowerSeries.X : QSeries) * PowerSeries.coeff (L - 2) (shiftZ G)) := by
          rw [coeff_shiftZ G L, coeff_shiftZ G (L - 1), ← hqL]; ring
        rw [hrew, map_add, map_add, h1, h2, add_zero, add_zero]
      · have hrew : PowerSeries.coeff L (shiftZ G) +
            (3 * (PowerSeries.X : QSeries) + (PowerSeries.X : QSeries) ^ (N + 1)) * PowerSeries.coeff (L - 1) (shiftZ G) + 0 =
            ((PowerSeries.X : QSeries) ^ L * PowerSeries.coeff L G +
              3 * (PowerSeries.X : QSeries) ^ L * PowerSeries.coeff (L - 1) G) +
            (PowerSeries.X : QSeries) ^ (N + 1) * PowerSeries.coeff (L - 1) (shiftZ G) := by
          rw [coeff_shiftZ G L, coeff_shiftZ G (L - 1), ← hqL]; ring
        rw [hrew, map_add, h1, add_zero]
    have heq := eqMod_trans (eqMod_symm hL_lhs) (hcoeff ▸ hL_rhs)
    intro n hn
    have hdiff := heq n hn
    have h1 : (1 - (PowerSeries.X : QSeries) ^ L) * PowerSeries.coeff L G -
        (PowerSeries.X : QSeries) * (3 * (PowerSeries.X : QSeries) ^ (L - 1) - 1) * PowerSeries.coeff (L - 1) G =
        (PowerSeries.coeff L G + (PowerSeries.X : QSeries) * PowerSeries.coeff (L - 1) G) -
        ((PowerSeries.X : QSeries) ^ L * PowerSeries.coeff L G +
          3 * (PowerSeries.X : QSeries) ^ L * PowerSeries.coeff (L - 1) G) := by
      have hqL : (PowerSeries.X : QSeries) * (PowerSeries.X : QSeries) ^ (L - 1) = (PowerSeries.X : QSeries) ^ L := by
        rw [← pow_succ', Nat.sub_add_cancel hL]
      linear_combination -3 * PowerSeries.coeff (L - 1) G * hqL
    have h0 : PowerSeries.coeff n ((1 - (PowerSeries.X : QSeries) ^ L) * PowerSeries.coeff L G -
        (PowerSeries.X : QSeries) * (3 * (PowerSeries.X : QSeries) ^ (L - 1) - 1) * PowerSeries.coeff (L - 1) G) = 0 := by
      rw [h1, map_sub, hdiff, sub_self]
    rw [map_sub] at h0
    linarith
  -- Solve recurrence by induction on L ≥ 1
  have hc0 : PowerSeries.coeff 0 G = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    dsimp only [G]
    rw [map_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    simp [facZ, invOneAddQZ, PowerSeries.constantCoeff_mk]
  have hc_formula : ∀ L : ℕ, 1 ≤ L →
      eqMod N (PowerSeries.coeff L G)
        ((2 * (PowerSeries.X : QSeries) ^ L * invOneSubX L) *
          ∏ j ∈ Finset.Ioo 0 L, (3 * (PowerSeries.X : QSeries) ^ j - 1) * invOneSubX j) := by
    intro L hL
    induction L with
    | zero => omega
    | succ L' ihL =>
      have hrec := hc_rec (L' + 1) (by omega)
      have hmul := eqMod_mul hrec (eqMod_refl N (invOneSubX (L' + 1)))
      have hleft : (1 - (PowerSeries.X : QSeries) ^ (L' + 1)) * PowerSeries.coeff (L' + 1) G *
          invOneSubX (L' + 1) = PowerSeries.coeff (L' + 1) G := by
        rw [mul_right_comm, one_sub_X_pow_mul_inv (by omega), one_mul]
      rw [hleft] at hmul
      cases L' with
      | zero =>
        simp only [zero_add, Nat.sub_self, pow_zero, hc0] at hmul ⊢
        refine eqMod_trans hmul ?_
        have heq : (PowerSeries.X : QSeries) * (3 * 1 - 1) * 1 * invOneSubX 1 =
            2 * (PowerSeries.X : QSeries) ^ 1 * invOneSubX 1 *
              ∏ j ∈ Finset.Ioo 0 1, (3 * (PowerSeries.X : QSeries) ^ j - 1) * invOneSubX j := by
          have : Finset.Ioo 0 1 = ∅ := by decide
          rw [this, Finset.prod_empty]; ring
        rw [heq]; exact eqMod_refl N _
      | succ L'' =>
        have ih' := ihL (by omega)
        have hstep := eqMod_trans hmul (eqMod_mul (eqMod_mul (eqMod_refl N _) ih') (eqMod_refl N _))
        refine eqMod_trans hstep ?_
        have hins : Finset.Ioo 0 (L'' + 2) = insert (L'' + 1) (Finset.Ioo 0 (L'' + 1)) := by
          ext j; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
        rw [hins, Finset.prod_insert (by simp)]
        have halg :
            (PowerSeries.X : QSeries) * (3 * (PowerSeries.X : QSeries) ^ (L'' + 1) - 1) *
              ((2 * (PowerSeries.X : QSeries) ^ (L'' + 1) * invOneSubX (L'' + 1)) *
                ∏ j ∈ Finset.Ioo 0 (L'' + 1), (3 * (PowerSeries.X : QSeries) ^ j - 1) * invOneSubX j) *
              invOneSubX (L'' + 2) =
            (2 * (PowerSeries.X : QSeries) ^ (L'' + 2) * invOneSubX (L'' + 2)) *
              (((3 * (PowerSeries.X : QSeries) ^ (L'' + 1) - 1) * invOneSubX (L'' + 1)) *
                ∏ j ∈ Finset.Ioo 0 (L'' + 1), (3 * (PowerSeries.X : QSeries) ^ j - 1) * invOneSubX j) := by
          rw [pow_succ' (PowerSeries.X : QSeries) (L'' + 1)]; ring
        rw [Nat.add_sub_cancel]
        rw [halg]
        exact eqMod_refl N _
  -- Compare evalOneTrunc N G with both partSeries N and prodBES N!
  have h1 : eqMod N (partSeries N) (evalOneTrunc N G) := by
    unfold partSeries evalOneTrunc
    rw [Finset.sum_range_succ', hc0, add_comm (∑ k ∈ Finset.range N, PowerSeries.coeff (k + 1) G) 1]
    refine eqMod_add (eqMod_refl N 1) ?_
    have hshift_sum : ∑ k ∈ Finset.range N, PowerSeries.coeff (k + 1) G =
        ∑ L ∈ Finset.Icc 1 N, PowerSeries.coeff L G := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro _ _ _ _ h; omega
      · intro L hL; rw [Finset.mem_Icc] at hL; exact ⟨L - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hshift_sum]
    exact eqMod_sum _ _ _ fun L hL => eqMod_symm (hc_formula L (Finset.mem_Icc.mp hL).1)
  have h2 : eqMod N (evalOneTrunc N G) (prodBES N) := by
    dsimp only [G, prodBES]
    refine eqMod_trans (eqMod_evalOneTrunc_prod N _ _ fun j hj => hasQOrd_facZ (Finset.mem_Icc.mp hj).1) ?_
    exact eqMod_prod _ _ _ fun j hj => eqMod_evalOneTrunc_facZ N (Finset.mem_Icc.mp hj).1
  exact eqMod_trans h1 h2

private lemma eqMod_M1Series_prodBES (N : ℕ) : eqMod N M1Series (prodBES N) :=
  eqMod_trans (eqMod_M1Series_partSeries N) (eqMod_partSeries_prodBES N)

/-! ### Part 2: Finite Gauss Theta Identity via Polynomial Functional Equation -/

section GaussTheta

private abbrev QPoly := Polynomial ℤ
private abbrev ZPoly := Polynomial QPoly

private def Q_jacobi (M : ℕ) : ZPoly :=
  ∏ j ∈ Finset.Icc 1 M,
    (1 - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * j - 1)) * (Polynomial.X : ZPoly)) *
    ((Polynomial.X : ZPoly) - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * j - 1)))

private lemma Q_jacobi_succ (M : ℕ) :
    Q_jacobi (M + 1) =
      Q_jacobi M *
        ((1 - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M + 1)) * (Polynomial.X : ZPoly)) *
         ((Polynomial.X : ZPoly) - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M + 1)))) := by
  unfold Q_jacobi
  have hins : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hins, Finset.prod_insert (by simp), mul_comm]
  congr 2

private lemma Q_jacobi_palindromic (M : ℕ) :
    (∀ i, 2 * M < i → (Q_jacobi M).coeff i = 0) ∧
    (∀ i ≤ 2 * M, (Q_jacobi M).coeff i = (Q_jacobi M).coeff (2 * M - i)) := by
  induction M with
  | zero =>
    have h0 : Q_jacobi 0 = 1 := by simp [Q_jacobi]
    rw [h0]
    exact ⟨fun i hi => by rw [Polynomial.coeff_one, ite_eq_right (by omega)],
      fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0
        rfl⟩
  | succ M ih =>
    rw [Q_jacobi_succ]
    set a : QPoly := (Polynomial.X : QPoly) ^ (2 * M + 1)
    have hfac : (1 - Polynomial.C a * (Polynomial.X : ZPoly)) * ((Polynomial.X : ZPoly) - Polynomial.C a) =
        Polynomial.C (-a) + Polynomial.C (1 + a ^ 2) * (Polynomial.X : ZPoly) +
          Polynomial.C (-a) * (Polynomial.X : ZPoly) ^ 2 := by
      simp only [map_neg, map_add, map_one, map_pow]; ring
    rw [hfac]
    have hcoeff : ∀ k : ℕ, (Q_jacobi M * (Polynomial.C (-a) + Polynomial.C (1 + a ^ 2) * (Polynomial.X : ZPoly) +
          Polynomial.C (-a) * (Polynomial.X : ZPoly) ^ 2)).coeff k =
        (-a) * (Q_jacobi M).coeff k +
        (if 1 ≤ k then (1 + a ^ 2) * (Q_jacobi M).coeff (k - 1) else 0) +
        (if 2 ≤ k then (-a) * (Q_jacobi M).coeff (k - 2) else 0) := by
      intro k
      rw [mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add,
        mul_comm (Q_jacobi M) (Polynomial.C (-a)), Polynomial.coeff_C_mul,
        show Q_jacobi M * (Polynomial.C (1 + a ^ 2) * (Polynomial.X : ZPoly)) =
          Polynomial.C (1 + a ^ 2) * ((Polynomial.X : ZPoly) * Q_jacobi M) by ring,
        Polynomial.coeff_C_mul,
        show Q_jacobi M * (Polynomial.C (-a) * (Polynomial.X : ZPoly) ^ 2) =
          Polynomial.C (-a) * ((Polynomial.X : ZPoly) ^ 2 * Q_jacobi M) by ring,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      congr 1
      · congr 1
        cases k with
        | zero => simp
        | succ k' => simp [Polynomial.coeff_X_mul]
      · split_ifs <;> ring
    constructor
    · intro i hi
      rw [hcoeff i]
      have h0 : (Q_jacobi M).coeff i = 0 := ih.1 i (by omega)
      have h1 : (Q_jacobi M).coeff (i - 1) = 0 := ih.1 (i - 1) (by omega)
      have h2 : (Q_jacobi M).coeff (i - 2) = 0 := ih.1 (i - 2) (by omega)
      rw [h0, h1, h2]; simp
    · intro i hi
      rw [hcoeff i, hcoeff (2 * (M + 1) - i)]
      -- Match the 3 terms: coeff i ↔ coeff (2M + 2 - i - 2), coeff (i-1) ↔ coeff (2M + 2 - i - 1), coeff (i-2) ↔ coeff (2M + 2 - i)
      have ht1 : (Q_jacobi M).coeff i = if 2 ≤ 2 * (M + 1) - i then (Q_jacobi M).coeff (2 * (M + 1) - i - 2) else 0 := by
        split_ifs with h
        · rw [ih.2 i (by omega)]; congr 1; omega
        · exact ih.1 i (by omega)
      have ht3 : (if 2 ≤ i then (Q_jacobi M).coeff (i - 2) else 0) = (Q_jacobi M).coeff (2 * (M + 1) - i) := by
        split_ifs with h
        · rw [ih.2 (i - 2) (by omega)]; congr 1; omega
        · symm; exact ih.1 (2 * (M + 1) - i) (by omega)
      have ht2 : (if 1 ≤ i then (Q_jacobi M).coeff (i - 1) else 0) =
          (if 1 ≤ 2 * (M + 1) - i then (Q_jacobi M).coeff (2 * (M + 1) - i - 1) else 0) := by
        split_ifs with h1 h2
        · rw [ih.2 (i - 1) (by omega)]; congr 1; omega
        · exact ih.1 (i - 1) (by omega)
        · symm; exact ih.1 (2 * (M + 1) - i - 1) (by omega)
        · rfl
      have hmul1 : (-a) * (if 2 ≤ 2 * (M + 1) - i then (Q_jacobi M).coeff (2 * (M + 1) - i - 2) else 0) =
          if 2 ≤ 2 * (M + 1) - i then (-a) * (Q_jacobi M).coeff (2 * (M + 1) - i - 2) else 0 := by
        split_ifs <;> ring
      have hmul2 : (1 + a ^ 2) * (if 1 ≤ i then (Q_jacobi M).coeff (i - 1) else 0) =
          if 1 ≤ i then (1 + a ^ 2) * (Q_jacobi M).coeff (i - 1) else 0 := by split_ifs <;> ring
      have hmul2' : (1 + a ^ 2) * (if 1 ≤ 2 * (M + 1) - i then (Q_jacobi M).coeff (2 * (M + 1) - i - 1) else 0) =
          if 1 ≤ 2 * (M + 1) - i then (1 + a ^ 2) * (Q_jacobi M).coeff (2 * (M + 1) - i - 1) else 0 := by split_ifs <;> ring
      have hmul3 : (-a) * (if 2 ≤ i then (Q_jacobi M).coeff (i - 2) else 0) =
          if 2 ≤ i then (-a) * (Q_jacobi M).coeff (i - 2) else 0 := by split_ifs <;> ring
      rw [← hmul2, ← hmul2', ← hmul3, ← hmul1, ht1, ht2, ht3]
      ring

private lemma Q_jacobi_coeff_top (M : ℕ) :
    (Q_jacobi M).coeff (2 * M) = (-1 : QPoly) ^ M * (Polynomial.X : QPoly) ^ (M ^ 2) := by
  induction M with
  | zero => simp [Q_jacobi]
  | succ M ih =>
    rw [Q_jacobi_succ]
    set a : QPoly := (Polynomial.X : QPoly) ^ (2 * M + 1)
    have hfac : (1 - Polynomial.C a * (Polynomial.X : ZPoly)) * ((Polynomial.X : ZPoly) - Polynomial.C a) =
        Polynomial.C (-a) + Polynomial.C (1 + a ^ 2) * (Polynomial.X : ZPoly) +
          Polynomial.C (-a) * (Polynomial.X : ZPoly) ^ 2 := by
      simp only [map_neg, map_add, map_one, map_pow]; ring
    rw [hfac, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    rw [mul_comm (Q_jacobi M) (Polynomial.C (-a)), Polynomial.coeff_C_mul,
      (Q_jacobi_palindromic M).1 (2 * (M + 1)) (by omega), mul_zero, zero_add]
    rw [show Q_jacobi M * (Polynomial.C (1 + a ^ 2) * (Polynomial.X : ZPoly)) =
      Polynomial.C (1 + a ^ 2) * ((Polynomial.X : ZPoly) * Q_jacobi M) by ring,
      Polynomial.coeff_C_mul,
      show 2 * (M + 1) = (2 * M + 1) + 1 by omega, Polynomial.coeff_X_mul,
      (Q_jacobi_palindromic M).1 (2 * M + 1) (by omega), mul_zero, zero_add]
    rw [show Q_jacobi M * (Polynomial.C (-a) * (Polynomial.X : ZPoly) ^ 2) =
      Polynomial.C (-a) * ((Polynomial.X : ZPoly) ^ 2 * Q_jacobi M) by ring,
      Polynomial.coeff_C_mul, show 2 * M + 1 + 1 = 2 * M + 2 by omega,
      Polynomial.coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel, ih]
    dsimp only [a]
    rw [show (M + 1) ^ 2 = (2 * M + 1) + M ^ 2 by ring, pow_add, pow_succ']
    ring

private def scaleZ (P : ZPoly) : ZPoly :=
  P.comp (Polynomial.C ((Polynomial.X : QPoly) ^ 2) * (Polynomial.X : ZPoly))

private lemma coeff_scaleZ (P : ZPoly) (i : ℕ) :
    (scaleZ P).coeff i = (Polynomial.X : QPoly) ^ (2 * i) * P.coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    dsimp only [scaleZ] at ihp ihq ⊢
    simp only [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n c =>
    dsimp only [scaleZ]
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← pow_mul, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; ring
    · ring

private lemma Q_jacobi_func_eq (M : ℕ) :
    (Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M)) -
      Polynomial.C (Polynomial.X : QPoly) * (Polynomial.X : ZPoly)) * scaleZ (Q_jacobi M) =
    Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M)) *
      (1 - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M + 1)) * (Polynomial.X : ZPoly)) *
      Q_jacobi M := by
  by_cases hM0 : M = 0
  · subst hM0
    simp [Q_jacobi, scaleZ]
  · have hM1 : 1 ≤ M := by omega
    unfold Q_jacobi scaleZ
    rw [Polynomial.prod_comp]
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    -- Product 1: ∏_{j=1}^M (1 - q^(2j-1) * q^2 * z) = ∏_{j=1}^M (1 - q^(2j+1) * z)
    have hP1 : (1 - Polynomial.C (Polynomial.X : QPoly) * (Polynomial.X : ZPoly)) *
        ∏ j ∈ Finset.Icc 1 M,
          (1 - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * j - 1)) *
            (Polynomial.C ((Polynomial.X : QPoly) ^ 2) * (Polynomial.X : ZPoly))) =
        (1 - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M + 1)) * (Polynomial.X : ZPoly)) *
        ∏ j ∈ Finset.Icc 1 M,
          (1 - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * j - 1)) * (Polynomial.X : ZPoly)) := by
      have hshift : ∏ j ∈ Finset.Icc 1 M,
          (1 - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * j - 1)) *
            (Polynomial.C ((Polynomial.X : QPoly) ^ 2) * (Polynomial.X : ZPoly))) =
          ∏ k ∈ Finset.Icc 2 (M + 1),
            (1 - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * k - 1)) * (Polynomial.X : ZPoly)) := by
        refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro _ _ _ _ h; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [← mul_assoc, ← map_mul, ← pow_add, show 2 * j - 1 + 2 = 2 * (j + 1) - 1 by omega]
      rw [hshift]
      have h1 : Finset.Icc 1 (M + 1) = insert 1 (Finset.Icc 2 (M + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hl : (1 - Polynomial.C (Polynomial.X : QPoly) * (Polynomial.X : ZPoly)) *
          ∏ k ∈ Finset.Icc 2 (M + 1),
            (1 - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * k - 1)) * (Polynomial.X : ZPoly)) =
          ∏ k ∈ Finset.Icc 1 (M + 1),
            (1 - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * k - 1)) * (Polynomial.X : ZPoly)) := by
        rw [h1, Finset.prod_insert (by simp)]; simp
      have hr : (1 - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M + 1)) * (Polynomial.X : ZPoly)) *
          ∏ k ∈ Finset.Icc 1 M,
            (1 - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * k - 1)) * (Polynomial.X : ZPoly)) =
          ∏ k ∈ Finset.Icc 1 (M + 1),
            (1 - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * k - 1)) * (Polynomial.X : ZPoly)) := by
        rw [h2, Finset.prod_insert (by simp), show 2 * (M + 1) - 1 = 2 * M + 1 by omega]
      rw [hl, hr]
    -- Product 2: (q^(2M) - q z) * ∏_{j=1}^M (q^2 z - q^(2j-1)) = q^(2M) * (1 - q z) * ∏_{j=1}^M (z - q^(2j-1))
    have hP2 : (Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M)) -
          Polynomial.C (Polynomial.X : QPoly) * (Polynomial.X : ZPoly)) *
        ∏ j ∈ Finset.Icc 1 M,
          (Polynomial.C ((Polynomial.X : QPoly) ^ 2) * (Polynomial.X : ZPoly) -
            Polynomial.C ((Polynomial.X : QPoly) ^ (2 * j - 1))) =
        Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M)) *
          (1 - Polynomial.C (Polynomial.X : QPoly) * (Polynomial.X : ZPoly)) *
        ∏ j ∈ Finset.Icc 1 M,
          ((Polynomial.X : ZPoly) - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * j - 1))) := by
      have hins1 : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hinsM : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      conv_lhs => rw [hins1, Finset.prod_insert (by simp)]
      have hshift2 : ∏ j ∈ Finset.Icc 2 M,
          (Polynomial.C ((Polynomial.X : QPoly) ^ 2) * (Polynomial.X : ZPoly) -
            Polynomial.C ((Polynomial.X : QPoly) ^ (2 * j - 1))) =
          Polynomial.C ((Polynomial.X : QPoly) ^ (2 * (M - 1))) *
            ∏ k ∈ Finset.Icc 1 (M - 1),
              ((Polynomial.X : ZPoly) - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * k - 1))) := by
        have hfac2 : ∀ j ∈ Finset.Icc 2 M,
            Polynomial.C ((Polynomial.X : QPoly) ^ 2) * (Polynomial.X : ZPoly) -
              Polynomial.C ((Polynomial.X : QPoly) ^ (2 * j - 1)) =
            Polynomial.C ((Polynomial.X : QPoly) ^ 2) *
              ((Polynomial.X : ZPoly) - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * (j - 1) - 1))) := by
          intro j hj
          have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [mul_sub, ← map_mul, ← pow_add]
          congr 3; omega
        rw [Finset.prod_congr rfl hfac2, Finset.prod_mul_distrib, Finset.prod_const]
        have hcard : (Finset.Icc 2 M).card = M - 1 := by rw [Nat.card_Icc]; omega
        rw [hcard, ← map_pow, ← pow_mul]
        congr 1
        refine Finset.prod_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 h; simp only [Finset.mem_Icc] at hj1 hj2; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hshift2, hinsM, Finset.prod_insert (by simp; omega)]
      have hfirst : Polynomial.C ((Polynomial.X : QPoly) ^ 2) * (Polynomial.X : ZPoly) -
          Polynomial.C ((Polynomial.X : QPoly) ^ (2 * 1 - 1)) =
          (-Polynomial.C (Polynomial.X : QPoly)) * (1 - Polynomial.C (Polynomial.X : QPoly) * (Polynomial.X : ZPoly)) := by
        simp only [show 2 * 1 - 1 = 1 by rfl, pow_one, sq, map_mul]; ring
      have hfront : Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M)) -
          Polynomial.C (Polynomial.X : QPoly) * (Polynomial.X : ZPoly) =
          (-Polynomial.C (Polynomial.X : QPoly)) *
            ((Polynomial.X : ZPoly) - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M - 1))) := by
        have h2M : (Polynomial.X : QPoly) * (Polynomial.X : QPoly) ^ (2 * M - 1) =
            (Polynomial.X : QPoly) ^ (2 * M) := by
          rw [← pow_succ']; congr 1; omega
        have hC : Polynomial.C (Polynomial.X : QPoly) * Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M - 1)) =
            Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M)) := by
          rw [← map_mul, h2M]
        linear_combination -hC
      rw [hfirst, hfront]
      have hpow2M : (-Polynomial.C (Polynomial.X : QPoly)) * (-Polynomial.C (Polynomial.X : QPoly)) *
          Polynomial.C ((Polynomial.X : QPoly) ^ (2 * (M - 1))) =
          Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M)) := by
        have h2M : (Polynomial.X : QPoly) ^ 2 * (Polynomial.X : QPoly) ^ (2 * (M - 1)) =
            (Polynomial.X : QPoly) ^ (2 * M) := by
          rw [← pow_add]; congr 1; omega
        have hC : Polynomial.C (Polynomial.X : QPoly) ^ 2 * Polynomial.C ((Polynomial.X : QPoly) ^ (2 * (M - 1))) =
            Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M)) := by
          rw [← map_pow, ← map_mul, h2M]
        linear_combination hC
      calc (-Polynomial.C (Polynomial.X : QPoly)) *
              ((Polynomial.X : ZPoly) - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M - 1))) *
            ((-Polynomial.C (Polynomial.X : QPoly)) *
                (1 - Polynomial.C (Polynomial.X : QPoly) * (Polynomial.X : ZPoly)) *
              (Polynomial.C ((Polynomial.X : QPoly) ^ (2 * (M - 1))) *
                ∏ k ∈ Finset.Icc 1 (M - 1),
                  ((Polynomial.X : ZPoly) - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * k - 1)))))
          = ((-Polynomial.C (Polynomial.X : QPoly)) * (-Polynomial.C (Polynomial.X : QPoly)) *
              Polynomial.C ((Polynomial.X : QPoly) ^ (2 * (M - 1)))) *
            (1 - Polynomial.C (Polynomial.X : QPoly) * (Polynomial.X : ZPoly)) *
            (((Polynomial.X : ZPoly) - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M - 1))) *
              ∏ k ∈ Finset.Icc 1 (M - 1),
                ((Polynomial.X : ZPoly) - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * k - 1)))) := by ring
        _ = _ := by rw [hpow2M]
    -- Combine hP1 and hP2!
    calc _ = ((Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M)) -
                Polynomial.C (Polynomial.X : QPoly) * (Polynomial.X : ZPoly)) *
              ∏ j ∈ Finset.Icc 1 M,
                (Polynomial.C ((Polynomial.X : QPoly) ^ 2) * (Polynomial.X : ZPoly) -
                  Polynomial.C ((Polynomial.X : QPoly) ^ (2 * j - 1)))) *
            ∏ j ∈ Finset.Icc 1 M,
              (1 - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * j - 1)) *
                (Polynomial.C ((Polynomial.X : QPoly) ^ 2) * (Polynomial.X : ZPoly))) := by ring
      _ = Polynomial.C ((Polynomial.X : QPoly) ^ (2 * M)) *
            ((1 - Polynomial.C (Polynomial.X : QPoly) * (Polynomial.X : ZPoly)) *
              ∏ j ∈ Finset.Icc 1 M,
                (1 - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * j - 1)) *
                  (Polynomial.C ((Polynomial.X : QPoly) ^ 2) * (Polynomial.X : ZPoly)))) *
            ∏ j ∈ Finset.Icc 1 M,
              ((Polynomial.X : ZPoly) - Polynomial.C ((Polynomial.X : QPoly) ^ (2 * j - 1))) := by
            rw [hP2]; ring
      _ = _ := by rw [hP1]; ring

private lemma Q_jacobi_coeff_formula (M k : ℕ) (hk : k ≤ M) :
    (∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * j))) * (Q_jacobi M).coeff (M + k) =
      (-1 : QPoly) ^ k * (Polynomial.X : QPoly) ^ (k ^ 2) *
        (∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : QPoly) ^ (2 * (M - j + 1)))) *
        (∏ j ∈ Finset.Ioc k M, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j)))) := by
  -- Step 1: one-step recurrence for 1 ≤ r ≤ M
  have hstep : ∀ r : ℕ, 1 ≤ r → r ≤ M →
      (1 - (Polynomial.X : QPoly) ^ (2 * (M + r))) * (Q_jacobi M).coeff (M + r) =
        -(Polynomial.X : QPoly) ^ (2 * r - 1) * (1 - (Polynomial.X : QPoly) ^ (2 * (M - r + 1))) *
          (Q_jacobi M).coeff (M + r - 1) := by
    intro r hr1 hrM
    have hcoeff := congrArg (fun P : ZPoly => P.coeff (M + r)) (Q_jacobi_func_eq M)
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
      show M + r = (M + r - 1) + 1 by omega, Polynomial.coeff_X_mul,
      coeff_scaleZ, coeff_scaleZ] at hcoeff
    rw [mul_assoc, Polynomial.coeff_C_mul, sub_mul, one_mul, Polynomial.coeff_sub,
      mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul] at hcoeff
    have hcancel : (Polynomial.X : QPoly) ^ (2 * M) *
        ((1 - (Polynomial.X : QPoly) ^ (2 * (M + r))) * (Q_jacobi M).coeff (M + r - 1 + 1)) =
        (Polynomial.X : QPoly) ^ (2 * M) *
        (-(Polynomial.X : QPoly) ^ (2 * r - 1) * (1 - (Polynomial.X : QPoly) ^ (2 * (M - r + 1))) *
          (Q_jacobi M).coeff (M + r - 1)) := by
      have he1 : (Polynomial.X : QPoly) ^ (2 * M) * (Polynomial.X : QPoly) ^ (2 * (M + r - 1 + 1)) =
          (Polynomial.X : QPoly) ^ (2 * M) * (Polynomial.X : QPoly) ^ (2 * (M + r)) := by
        congr 2; omega
      have he2 : (Polynomial.X : QPoly) * (Polynomial.X : QPoly) ^ (2 * (M + r - 1)) =
          (Polynomial.X : QPoly) ^ (2 * M) * (Polynomial.X : QPoly) ^ (2 * r - 1) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have he3 : (Polynomial.X : QPoly) ^ (2 * M) * (Polynomial.X : QPoly) ^ (2 * M + 1) =
          (Polynomial.X : QPoly) ^ (2 * M) * ((Polynomial.X : QPoly) ^ (2 * r - 1) *
            (Polynomial.X : QPoly) ^ (2 * (M - r + 1))) := by
        congr 1; rw [← pow_add]; congr 1; omega
      linear_combination -hcoeff + (Q_jacobi M).coeff (M + r - 1 + 1) * he1 -
        (Q_jacobi M).coeff (M + r - 1) * he2 + (Q_jacobi M).coeff (M + r - 1) * he3
    have hXne : (Polynomial.X : QPoly) ^ (2 * M) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have := mul_left_cancel₀ hXne hcancel
    simpa [Nat.sub_add_cancel (show 1 ≤ M + r by omega)] using this
  -- Step 2: iterate from 0 to r (for 0 ≤ r ≤ M)
  have hiter : ∀ r : ℕ, r ≤ M →
      (∏ j ∈ Finset.Icc 1 r, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j)))) * (Q_jacobi M).coeff (M + r) =
      (-1 : QPoly) ^ r * (Polynomial.X : QPoly) ^ (r ^ 2) *
        (∏ j ∈ Finset.Icc 1 r, (1 - (Polynomial.X : QPoly) ^ (2 * (M - j + 1)))) *
        (Q_jacobi M).coeff M := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ihr =>
      intro hr
      have hins : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      have hs := hstep (r + 1) (by omega) hr
      have hih := ihr (by omega)
      have hsub : M + (r + 1) - 1 = M + r := by omega
      rw [hsub] at hs
      calc (1 - (Polynomial.X : QPoly) ^ (2 * (M + (r + 1)))) *
              (∏ j ∈ Finset.Icc 1 r, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j)))) *
              (Q_jacobi M).coeff (M + (r + 1))
          = (∏ j ∈ Finset.Icc 1 r, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j)))) *
              ((1 - (Polynomial.X : QPoly) ^ (2 * (M + (r + 1)))) * (Q_jacobi M).coeff (M + (r + 1))) := by ring
        _ = (∏ j ∈ Finset.Icc 1 r, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j)))) *
              (-(Polynomial.X : QPoly) ^ (2 * (r + 1) - 1) * (1 - (Polynomial.X : QPoly) ^ (2 * (M - (r + 1) + 1))) *
                (Q_jacobi M).coeff (M + r)) := by rw [hs]
        _ = -(Polynomial.X : QPoly) ^ (2 * r + 1) * (1 - (Polynomial.X : QPoly) ^ (2 * (M - (r + 1) + 1))) *
              ((∏ j ∈ Finset.Icc 1 r, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j)))) * (Q_jacobi M).coeff (M + r)) := by
            have : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
            rw [this]; ring
        _ = -(Polynomial.X : QPoly) ^ (2 * r + 1) * (1 - (Polynomial.X : QPoly) ^ (2 * (M - (r + 1) + 1))) *
              ((-1 : QPoly) ^ r * (Polynomial.X : QPoly) ^ (r ^ 2) *
                (∏ j ∈ Finset.Icc 1 r, (1 - (Polynomial.X : QPoly) ^ (2 * (M - j + 1)))) *
                (Q_jacobi M).coeff M) := by rw [hih]
        _ = (-1 : QPoly) ^ (r + 1) * (Polynomial.X : QPoly) ^ ((r + 1) ^ 2) *
              ((1 - (Polynomial.X : QPoly) ^ (2 * (M - (r + 1) + 1))) *
                ∏ j ∈ Finset.Icc 1 r, (1 - (Polynomial.X : QPoly) ^ (2 * (M - j + 1)))) *
              (Q_jacobi M).coeff M := by
            rw [show (r + 1) ^ 2 = (2 * r + 1) + r ^ 2 by ring, pow_add, pow_succ']; ring
  -- Step 3: evaluate hiter at r = M to find (∏_{j=1}^M (1 - q^(2j))) * c_M = ∏_{j=1}^M (1 - q^(2(M+j)))
  have hcM : (∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * j))) * (Q_jacobi M).coeff M =
      ∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j))) := by
    have hM := hiter M le_rfl
    rw [show M + M = 2 * M by omega, Q_jacobi_coeff_top M] at hM
    have hrev : ∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * (M - j + 1))) =
        ∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * j)) := by
      refine Finset.prod_bij (fun j _ => M - j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 h; simp only [Finset.mem_Icc] at hj1 hj2; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨M - j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hrev] at hM
    have hlead_ne : (-1 : QPoly) ^ M * (Polynomial.X : QPoly) ^ (M ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ Polynomial.X_ne_zero)
    have hmul : ((-1 : QPoly) ^ M * (Polynomial.X : QPoly) ^ (M ^ 2)) *
        ((∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * j))) * (Q_jacobi M).coeff M) =
        ((-1 : QPoly) ^ M * (Polynomial.X : QPoly) ^ (M ^ 2)) *
        (∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j)))) := by
      linear_combination -hM
    exact mul_left_cancel₀ hlead_ne hmul
  -- Step 4: combine hiter k with hcM and cancel ∏_{j=1}^k (1 - q^(2(M+j)))
  have hprod_split : ∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j))) =
      (∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j)))) *
      (∏ j ∈ Finset.Ioc k M, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j)))) := by
    rw [← Finset.prod_union]
    · congr 1; ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    · rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hnz : ∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have h1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    intro h0
    have := congrArg (fun P : QPoly => P.coeff 0) h0
    have hexp : 2 * (M + j) ≠ 0 := by omega
    simp [Polynomial.coeff_zero_eq_eval_zero, zero_pow hexp] at this
  apply mul_left_cancel₀ hnz
  have hk_eq := hiter k hk
  calc (∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j)))) *
          ((∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * j))) * (Q_jacobi M).coeff (M + k))
      = (∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * j))) *
          ((∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j)))) * (Q_jacobi M).coeff (M + k)) := by ring
    _ = (∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * j))) *
          ((-1 : QPoly) ^ k * (Polynomial.X : QPoly) ^ (k ^ 2) *
            (∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : QPoly) ^ (2 * (M - j + 1)))) *
            (Q_jacobi M).coeff M) := by rw [hk_eq]
    _ = (-1 : QPoly) ^ k * (Polynomial.X : QPoly) ^ (k ^ 2) *
          (∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : QPoly) ^ (2 * (M - j + 1)))) *
          ((∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * j))) * (Q_jacobi M).coeff M) := by ring
    _ = (-1 : QPoly) ^ k * (Polynomial.X : QPoly) ^ (k ^ 2) *
          (∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : QPoly) ^ (2 * (M - j + 1)))) *
          (∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j)))) := by rw [hcM]
    _ = _ := by rw [hprod_split]; ring

private lemma poly_prod_one_sub_X_pow_coeff {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (e : ι → ℕ) (m : ℕ) (hm : ∀ i ∈ s, m < e i) :
    ∀ n ≤ m, (∏ i ∈ s, (1 - (Polynomial.X : QPoly) ^ (e i))).coeff n =
      if n = 0 then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro n _
    rw [Finset.prod_empty, Polynomial.coeff_one]
  | insert a s has ih =>
    intro n hn
    rw [Finset.prod_insert has, sub_mul, one_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow_mul']
    have ha : m < e a := hm a (Finset.mem_insert_self a s)
    rw [ite_eq_right (by omega), sub_zero]
    exact ih (fun i hi => hm i (Finset.mem_insert_of_mem hi)) n hn

private lemma gauss_theta_poly_coeff (M n : ℕ) (hn : n ≤ M) :
    (∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * j)) *
        (1 - (Polynomial.X : QPoly) ^ (2 * j - 1)) ^ 2).coeff n =
      (if n = 0 then (1 : ℤ) else 0) +
        2 * ∑ k ∈ Finset.Icc 1 M, if n = k ^ 2 then (-1 : ℤ) ^ k else 0 := by
  have heval1 : (Q_jacobi M).eval 1 =
      ∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * j - 1)) ^ 2 := by
    unfold Q_jacobi
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, mul_one, sq]
  have hsum_eval : (Q_jacobi M).eval 1 = ∑ i ∈ Finset.range (2 * M + 1), (Q_jacobi M).coeff i := by
    rw [Polynomial.eval_eq_sum_range' (n := 2 * M + 1)]
    · simp
    · by_cases h0 : Q_jacobi M = 0
      · rw [h0]; simp
      · rw [Polynomial.natDegree_lt_iff_degree_lt h0]
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro i hi
        exact (Q_jacobi_palindromic M).1 i (by omega)
  have hprod_eval : ∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * j)) *
        (1 - (Polynomial.X : QPoly) ^ (2 * j - 1)) ^ 2 =
      (∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * j))) *
        ∑ i ∈ Finset.range (2 * M + 1), (Q_jacobi M).coeff i := by
    rw [Finset.prod_mul_distrib, ← heval1, hsum_eval]
  rw [hprod_eval, Finset.mul_sum, Polynomial.finsetSum_coeff]
  -- Split ∑_{i=0}^{2M} into i = M, and symmetric pairs (M + k, M - k) for k ∈ Icc 1 M
  have hsplit : ∑ i ∈ Finset.range (2 * M + 1),
      ((∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * j))) * (Q_jacobi M).coeff i).coeff n =
      ((∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * j))) * (Q_jacobi M).coeff M).coeff n +
      2 * ∑ k ∈ Finset.Icc 1 M,
        ((∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * j))) * (Q_jacobi M).coeff (M + k)).coeff n := by
    set F : ℕ → ℤ := fun i =>
      ((∏ j ∈ Finset.Icc 1 M, (1 - (Polynomial.X : QPoly) ^ (2 * j))) * (Q_jacobi M).coeff i).coeff n
    have hsym : ∀ k ∈ Finset.Icc 1 M, F (M - k) = F (M + k) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      dsimp only [F]
      have hpal := (Q_jacobi_palindromic M).2 (M - k) (by omega)
      have hsub : 2 * M - (M - k) = M + k := by omega
      rw [hsub] at hpal
      rw [hpal]
    have hrange : Finset.range (2 * M + 1) =
        insert M ((Finset.Icc 1 M).image (fun k => M - k) ∪ (Finset.Icc 1 M).image (fun k => M + k)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      constructor
      · intro hi
        by_cases hlt : i < M
        · right; left; exact ⟨M - i, ⟨by omega, by omega⟩, by omega⟩
        · by_cases heq : i = M
          · left; exact heq
          · right; right; exact ⟨i - M, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    have hnotM : M ∉ ((Finset.Icc 1 M).image (fun k => M - k) ∪ (Finset.Icc 1 M).image (fun k => M + k)) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
      exact ⟨fun k hk _ => by omega, fun k hk _ => by omega⟩
    have hdisj : Disjoint ((Finset.Icc 1 M).image (fun k => M - k))
        ((Finset.Icc 1 M).image (fun k => M + k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
      rcases hx1 with ⟨k1, hk1, rfl⟩
      rcases hx2 with ⟨k2, hk2, h⟩
      omega
    rw [hrange, Finset.sum_insert hnotM, Finset.sum_union hdisj]
    rw [Finset.sum_image (fun a ha b hb h => by
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega)]
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
    rw [Finset.sum_congr rfl hsym]
    ring
  rw [hsplit]
  congr 1
  · -- k = 0 term
    have h0 := Q_jacobi_coeff_formula M 0 (Nat.zero_le M)
    simp only [add_zero, pow_zero, zero_pow (by decide : 2 ≠ 0), one_mul,
      Finset.Icc_eq_empty (by decide : ¬ (1 ≤ 0)), Finset.prod_empty, mul_one] at h0
    rw [h0]
    exact poly_prod_one_sub_X_pow_coeff (Finset.Ioc 0 M) (fun j => 2 * (M + j)) M
      (fun j hj => by rw [Finset.mem_Ioc] at hj; omega) n hn
  · congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [Q_jacobi_coeff_formula M k hk.2]
    have hshift : ((-1 : QPoly) ^ k * (Polynomial.X : QPoly) ^ (k ^ 2) *
        (∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : QPoly) ^ (2 * (M - j + 1)))) *
        (∏ j ∈ Finset.Ioc k M, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j))))).coeff n =
        (-1 : ℤ) ^ k * ((Polynomial.X : QPoly) ^ (k ^ 2) *
          ((∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : QPoly) ^ (2 * (M - j + 1)))) *
           (∏ j ∈ Finset.Ioc k M, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j)))))).coeff n := by
      rw [show (-1 : QPoly) ^ k = Polynomial.C ((-1 : ℤ) ^ k) by simp]
      rw [mul_assoc, mul_assoc, Polynomial.coeff_C_mul]
    rw [hshift, Polynomial.coeff_X_pow_mul']
    by_cases hle : k ^ 2 ≤ n
    · rw [ite_eq_left hle]
      -- Need coeff (n - k^2) of the product of (1 - q^e) where every e > n - k^2!
      have he_gt1 : ∀ j ∈ Finset.Icc 1 k, n - k ^ 2 < 2 * (M - j + 1) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hjM : j ≤ M := le_trans hj.2 hk.2
        have h1 : (n : ℤ) - (k : ℤ) ^ 2 < 2 * ((M : ℤ) - (j : ℤ) + 1) := by
          have : (0 : ℤ) ≤ ((k : ℤ) - 1) ^ 2 := sq_nonneg _
          have : (j : ℤ) ≤ k := by exact_mod_cast hj.2
          have : (n : ℤ) ≤ M := by exact_mod_cast hn
          have : (0 : ℤ) ≤ M := Nat.cast_nonneg M
          nlinarith
        zify [hle, hjM]
        exact h1
      have he_gt2 : ∀ j ∈ Finset.Ioc k M, n - k ^ 2 < 2 * (M + j) := by
        intro j hj; rw [Finset.mem_Ioc] at hj; omega
      rw [Polynomial.coeff_mul]
      have hterm_prod : ∀ p ∈ Finset.antidiagonal (n - k ^ 2),
          (∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : QPoly) ^ (2 * (M - j + 1)))).coeff p.1 *
          (∏ j ∈ Finset.Ioc k M, (1 - (Polynomial.X : QPoly) ^ (2 * (M + j)))).coeff p.2 =
          (if p.1 = 0 then (1 : ℤ) else 0) * (if p.2 = 0 then 1 else 0) := by
        intro p hp
        have hp_sum := Finset.mem_antidiagonal.mp hp
        rw [poly_prod_one_sub_X_pow_coeff _ _ (n - k ^ 2) he_gt1 p.1 (by omega),
          poly_prod_one_sub_X_pow_coeff _ _ (n - k ^ 2) he_gt2 p.2 (by omega)]
      rw [Finset.sum_congr rfl hterm_prod]
      by_cases heq : n = k ^ 2
      · subst heq
        simp
      · rw [ite_eq_right heq]
        have hzero : ∑ p ∈ Finset.antidiagonal (n - k ^ 2),
            (if p.1 = 0 then (1 : ℤ) else 0) * (if p.2 = 0 then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          have hp_sum := Finset.mem_antidiagonal.mp hp
          by_cases h1 : p.1 = 0
          · have h2 : p.2 ≠ 0 := by omega
            simp [h1, h2]
          · simp [h1]
        rw [hzero, mul_zero]
    · rw [ite_eq_right hle, mul_zero, ite_eq_right (by omega)]

end GaussTheta

private def ASeries (N : ℕ) : PowerSeries ℤ :=
  ∑ m ∈ Finset.Icc 1 N, PowerSeries.C ((-1 : ℤ) ^ m) * (PowerSeries.X : PowerSeries ℤ) ^ (m ^ 2)

private def phiNeg (N : ℕ) : PowerSeries ℤ := 1 + 2 * ASeries N

private lemma eqMod_gauss_theta (N : ℕ) :
    eqMod N (∏ j ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j)) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j - 1)) ^ 2) (phiNeg N) := by
  intro n hn
  have hcast : ∀ P : Polynomial ℤ, PowerSeries.coeff n (P : PowerSeries ℤ) = P.coeff n :=
    fun P => Polynomial.coeff_coe P n
  have hprod_cast_gen : ∀ s : Finset ℕ,
      (∏ j ∈ s, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j)) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j - 1)) ^ 2) =
      ((∏ j ∈ s, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * j)) *
        (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * j - 1)) ^ 2 : Polynomial ℤ) : PowerSeries ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has, ih]
      simp [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_one, Polynomial.coe_X]
  have hprod_cast := hprod_cast_gen (Finset.Icc 1 N)
  rw [hprod_cast, hcast, gauss_theta_poly_coeff N n hn]
  unfold phiNeg ASeries
  rw [map_add, PowerSeries.coeff_one,
    show (2 : PowerSeries ℤ) * _ = PowerSeries.C 2 * _ by rfl,
    PowerSeries.coeff_C_mul, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> ring

/-- **Lemma 3.1 (`arXiv:2612.30858`)**: `M1Series ≡ phiNeg N * P_N (mod X^(N+1))`. -/
private def PSeries (N : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.Icc 1 N, (1 + 4 * (PowerSeries.X : PowerSeries ℤ) ^ j * invOneSubX j)

private lemma eqMod_M1Series_phi_mul_P (N : ℕ) :
    eqMod N M1Series (phiNeg N * PSeries N) := by
  refine eqMod_trans (eqMod_M1Series_prodBES N) ?_
  -- Step 1: prodBES N = (∏_{j=1}^N (1 - X^j)^2 * invOneSubX (2*j)) * PSeries N
  have hfac : prodBES N =
      (∏ j ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) ^ 2 * invOneSubX (2 * j)) *
        PSeries N := by
    unfold prodBES PSeries
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have h1 := one_sub_X_pow_mul_inv hj1
    have h2 := one_add_X_pow_mul_inv hj1
    have h3 := one_sub_X_pow_mul_inv (show 1 ≤ 2 * j by omega)
    have hdiff : 1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j) =
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) * (1 + (PowerSeries.X : PowerSeries ℤ) ^ j) := by
      rw [show 2 * j = j + j by omega, pow_add]; ring
    -- Multiply (1 - X^j) * (1 + X^j) * invOneSubX (2*j) = 1
    have hinv2 : (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) * invOneSubX (2 * j) =
        invOneAddX j := by
      calc (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) * invOneSubX (2 * j)
          = (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) * invOneSubX (2 * j) *
              ((1 + (PowerSeries.X : PowerSeries ℤ) ^ j) * invOneAddX j) := by rw [h2, mul_one]
        _ = ((1 - (PowerSeries.X : PowerSeries ℤ) ^ j) * (1 + (PowerSeries.X : PowerSeries ℤ) ^ j) *
              invOneSubX (2 * j)) * invOneAddX j := by ring
        _ = ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j)) * invOneSubX (2 * j)) * invOneAddX j := by rw [hdiff]
        _ = invOneAddX j := by rw [h3, one_mul]
    have hPfac : (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) *
        (1 + 4 * (PowerSeries.X : PowerSeries ℤ) ^ j * invOneSubX j) =
        1 + 3 * (PowerSeries.X : PowerSeries ℤ) ^ j := by
      calc (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) *
              (1 + 4 * (PowerSeries.X : PowerSeries ℤ) ^ j * invOneSubX j)
          = (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) +
              4 * (PowerSeries.X : PowerSeries ℤ) ^ j *
                ((1 - (PowerSeries.X : PowerSeries ℤ) ^ j) * invOneSubX j) := by ring
        _ = 1 + 3 * (PowerSeries.X : PowerSeries ℤ) ^ j := by rw [h1]; ring
    calc (1 + 3 * (PowerSeries.X : PowerSeries ℤ) ^ j) * invOneAddX j
        = ((1 - (PowerSeries.X : PowerSeries ℤ) ^ j) *
            (1 + 4 * (PowerSeries.X : PowerSeries ℤ) ^ j * invOneSubX j)) *
            ((1 - (PowerSeries.X : PowerSeries ℤ) ^ j) * invOneSubX (2 * j)) := by rw [hPfac, hinv2]
      _ = (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) ^ 2 * invOneSubX (2 * j) *
            (1 + 4 * (PowerSeries.X : PowerSeries ℤ) ^ j * invOneSubX j) := by ring
  rw [hfac]
  refine eqMod_mul ?_ (eqMod_refl N _)
  -- Step 2: ∏_{j=1}^N (1 - X^j)^2 * invOneSubX (2*j) ≡ ∏_{j=1}^N (1 - X^(2j))(1 - X^(2j-1))^2 ≡ phiNeg N
  refine eqMod_trans ?_ (eqMod_gauss_theta N)
  -- Compare both with ∏_{j=1}^{2N} (1 - X^j)^2 * ∏_{j=1}^N invOneSubX (2*j)
  have hdrop : eqMod N
      (∏ j ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) ^ 2)
      (∏ j ∈ Finset.Icc 1 (2 * N), (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) ^ 2) := by
    have hsplit : Finset.Icc 1 (2 * N) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.prod_union hdisj]
    have htail : eqMod N (∏ j ∈ Finset.Icc (N + 1) (2 * N), (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) ^ 2) 1 := by
      have h1 : eqMod N (∏ j ∈ Finset.Icc (N + 1) (2 * N), (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) ^ 2)
          (∏ _j ∈ Finset.Icc (N + 1) (2 * N), (1 : PowerSeries ℤ)) := by
        refine eqMod_prod _ _ _ fun j hj => ?_
        have hjN : N < j := by rw [Finset.mem_Icc] at hj; omega
        have hlin : eqMod N (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) 1 := by
          intro n hn
          rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, ite_eq_right (show n ≠ j by omega), sub_zero]
        simpa using eqMod_pow hlin 2
      simpa using h1
    simpa using eqMod_mul (eqMod_refl N _) (eqMod_symm htail)
  rw [Finset.prod_mul_distrib]
  refine eqMod_trans (eqMod_mul hdrop (eqMod_refl N _)) ?_
  -- Exact identity: (∏_{j=1}^{2N} (1 - X^j)^2) * (∏_{j=1}^N invOneSubX (2*j)) = ∏_{j=1}^N (1 - X^(2j))(1 - X^(2j-1))^2
  have hexact : (∏ j ∈ Finset.Icc 1 (2 * N), (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) ^ 2) *
      (∏ j ∈ Finset.Icc 1 N, invOneSubX (2 * j)) =
      ∏ j ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j)) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j - 1)) ^ 2 := by
    have heven_odd : ∏ j ∈ Finset.Icc 1 (2 * N), (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) ^ 2 =
        (∏ j ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j)) ^ 2) *
        (∏ j ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j - 1)) ^ 2) := by
      have hunion : Finset.Icc 1 (2 * N) =
          (Finset.Icc 1 N).image (fun j => 2 * j) ∪ (Finset.Icc 1 N).image (fun j => 2 * j - 1) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩
          by_cases he : m % 2 = 0
          · left; exact ⟨m / 2, ⟨by omega, by omega⟩, by omega⟩
          · right; exact ⟨(m + 1) / 2, ⟨by omega, by omega⟩, by omega⟩
        · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
      have hdisj : Disjoint ((Finset.Icc 1 N).image (fun j => 2 * j))
          ((Finset.Icc 1 N).image (fun j => 2 * j - 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_image, Finset.mem_Icc] at h1 h2
        rcases h1 with ⟨j1, _, rfl⟩; rcases h2 with ⟨j2, hj2, h⟩; omega
      rw [hunion, Finset.prod_union hdisj,
        Finset.prod_image (fun a _ b _ h => by omega),
        Finset.prod_image (fun a ha b hb h => by
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega)]
    rw [heven_odd, mul_right_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hinv := one_sub_X_pow_mul_inv (show 1 ≤ 2 * j by omega)
    calc (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j)) ^ 2 * invOneSubX (2 * j) *
            (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j - 1)) ^ 2
        = (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j)) *
            ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j)) * invOneSubX (2 * j)) *
            (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j - 1)) ^ 2 := by ring
      _ = (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j)) *
            (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j - 1)) ^ 2 := by rw [hinv, mul_one]
  rw [hexact]
  exact eqMod_refl N _

/-! ### Part 3: Coefficients of `A^m`, `B`, `B^2` and Master Congruences (Prop. 3.3) -/

private def BSeries (N : ℕ) : PowerSeries ℤ :=
  ∑ j ∈ Finset.Icc 1 N, (PowerSeries.X : PowerSeries ℤ) ^ j * invOneSubX j

private lemma coeff_BSeries {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    PowerSeries.coeff n (BSeries N) = (n.divisors.card : ℤ) := by
  unfold BSeries
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.Icc 1 N,
      PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ j * invOneSubX j) =
        if j ∣ n then (1 : ℤ) else 0 := by
    intro j hj
    rw [coeff_X_pow_mul_invOneSubX (Finset.mem_Icc.mp hj).1]
    simp [hn1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, _⟩, hd⟩; exact ⟨hd, by omega⟩
  · rintro ⟨hd, _⟩
    have hj1 : 1 ≤ j := Nat.pos_of_dvd_of_pos hd (by omega)
    have hjn : j ≤ n := Nat.le_of_dvd (by omega) hd
    exact ⟨⟨hj1, by omega⟩, hd⟩

private lemma coeff_zero_BSeries (N : ℕ) : PowerSeries.coeff 0 (BSeries N) = 0 := by
  unfold BSeries
  rw [map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [coeff_X_pow_mul_invOneSubX (Finset.mem_Icc.mp hj).1]; simp

private lemma coeff_BSeries_sq_mod_two {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    PowerSeries.coeff n (BSeries N ^ 2) ≡
      (if 2 ∣ n then ((n / 2).divisors.card : ℤ) else 0) [ZMOD 2] := by
  rw [sq, PowerSeries.coeff_mul]
  -- Pair off-diagonal terms (p.1, p.2) with (p.2, p.1); only p.1 = p.2 survives mod 2!
  have hsum_mod : ∑ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 (BSeries N) * PowerSeries.coeff p.2 (BSeries N) ≡
      (if 2 ∣ n then PowerSeries.coeff (n / 2) (BSeries N) ^ 2 else 0) [ZMOD 2] := by
    set S := Finset.antidiagonal n
    have hsplit : ∑ p ∈ S, PowerSeries.coeff p.1 (BSeries N) * PowerSeries.coeff p.2 (BSeries N) =
        (∑ p ∈ S.filter (fun p => p.1 = p.2), PowerSeries.coeff p.1 (BSeries N) * PowerSeries.coeff p.2 (BSeries N)) +
        (∑ p ∈ S.filter (fun p => p.1 < p.2), PowerSeries.coeff p.1 (BSeries N) * PowerSeries.coeff p.2 (BSeries N)) +
        (∑ p ∈ S.filter (fun p => p.2 < p.1), PowerSeries.coeff p.1 (BSeries N) * PowerSeries.coeff p.2 (BSeries N)) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.1 = p.2), add_assoc]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (S.filter fun p => ¬ p.1 = p.2) (fun p => p.1 < p.2)]
      congr 1 <;>
        (congr 1; ext p; simp only [Finset.mem_filter, and_assoc];
          exact and_congr_right fun _ => ⟨fun ⟨_, _⟩ => by omega, fun _ => ⟨by omega, by omega⟩⟩)
    have hgt_eq : ∑ p ∈ S.filter (fun p => p.2 < p.1),
          PowerSeries.coeff p.1 (BSeries N) * PowerSeries.coeff p.2 (BSeries N) =
        ∑ p ∈ S.filter (fun p => p.1 < p.2),
          PowerSeries.coeff p.1 (BSeries N) * PowerSeries.coeff p.2 (BSeries N) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [S, Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢; omega
      · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq; simp only [S, Finset.mem_filter, Finset.mem_antidiagonal] at hq
        exact ⟨(q.2, q.1), by simp only [S, Finset.mem_filter, Finset.mem_antidiagonal]; omega, rfl⟩
      · intro p _; ring
    have hdiag : ∑ p ∈ S.filter (fun p => p.1 = p.2),
          PowerSeries.coeff p.1 (BSeries N) * PowerSeries.coeff p.2 (BSeries N) =
        if 2 ∣ n then PowerSeries.coeff (n / 2) (BSeries N) ^ 2 else 0 := by
      by_cases h2 : 2 ∣ n
      · rw [ite_eq_left h2]
        have hset : S.filter (fun p => p.1 = p.2) = {(n / 2, n / 2)} := by
          ext ⟨a, b⟩; simp only [S, Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_singleton,
            Prod.mk.injEq]
          rcases h2 with ⟨m, rfl⟩; omega
        rw [hset, Finset.sum_singleton, sq]
      · rw [ite_eq_right h2]
        refine Finset.sum_eq_zero fun p hp => ?_
        simp only [S, Finset.mem_filter, Finset.mem_antidiagonal] at hp
        exact absurd ⟨p.1, by omega⟩ h2
    rw [hsplit, hgt_eq, hdiag]
    rw [Int.ModEq]; omega
  refine hsum_mod.trans ?_
  by_cases h2 : 2 ∣ n
  · rw [ite_eq_left h2, ite_eq_left h2]
    have hhalf1 : 1 ≤ n / 2 := by rcases h2 with ⟨m, rfl⟩; omega
    have hhalfN : n / 2 ≤ N := by omega
    rw [coeff_BSeries hhalf1 hhalfN]
    -- x^2 ≡ x [ZMOD 2]
    rw [Int.ModEq]
    have : ((n / 2).divisors.card : ℤ) ^ 2 - ((n / 2).divisors.card : ℤ) =
        ((n / 2).divisors.card : ℤ) * (((n / 2).divisors.card : ℤ) - 1) := by ring
    have hmod2 : ((n / 2).divisors.card : ℤ) % 2 = 0 ∨ ((n / 2).divisors.card : ℤ) % 2 = 1 := by omega
    rcases hmod2 with h | h
    · rw [sq, Int.mul_emod, h]; norm_num
    · rw [sq, Int.mul_emod, h]; norm_num
  · rw [ite_eq_right h2, ite_eq_right h2]

private lemma coeff_ASeries_pow (N m n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (ASeries N ^ m) = (-1 : ℤ) ^ n * (rCount m n : ℤ) := by
  rw [coeff_pow_eq]
  set SqSet : Finset ℕ := (Finset.Icc 1 N).image (fun a => a ^ 2)
  have hterm : ∀ x : ℕ, PowerSeries.coeff x (ASeries N) =
      if x ∈ SqSet then (-1 : ℤ) ^ x else 0 := by
    intro x
    unfold ASeries
    rw [map_sum]
    have h1 : ∀ a ∈ Finset.Icc 1 N,
        PowerSeries.coeff x (PowerSeries.C ((-1 : ℤ) ^ a) * (PowerSeries.X : PowerSeries ℤ) ^ (a ^ 2)) =
        if x = a ^ 2 then (-1 : ℤ) ^ x else 0 := by
      intro a _
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs with h
      · subst h
        have hpow : (-1 : ℤ) ^ a = (-1 : ℤ) ^ (a ^ 2) := by
          rcases Nat.even_or_odd a with ha | ha
          · rw [Even.neg_one_pow ha, Even.neg_one_pow (ha.pow_of_ne_zero (by decide))]
          · rw [Odd.neg_one_pow ha, Odd.neg_one_pow ha.pow]
        rw [hpow, mul_one]
      · simp
    rw [Finset.sum_congr rfl h1]
    by_cases hex : x ∈ SqSet
    · rw [ite_eq_left hex]
      obtain ⟨a0, ha0, hx0⟩ := Finset.mem_image.mp hex
      rw [Finset.sum_eq_single a0]
      · rw [ite_eq_left hx0.symm]
      · intro b _ hba
        rw [ite_eq_right]
        intro hxb
        have hsq : b ^ 2 = a0 ^ 2 := by omega
        exact hba (by nlinarith)
      · intro h; exact absurd ha0 h
    · rw [ite_eq_right hex]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [ite_eq_right (fun h => hex (Finset.mem_image.mpr ⟨a, ha, h.symm⟩))]
  -- Restrict to tuples c where every c i is a square a_i^2 with a_i ∈ Icc 1 N
  set S_c : Finset (Fin m → ℕ) :=
    (Fintype.piFinset fun _ : Fin m => Finset.range (n + 1)).filter (fun c => ∑ i : Fin m, c i = n)
  set S_sq : Finset (Fin m → ℕ) :=
    S_c.filter (fun c => ∀ i : Fin m, c i ∈ SqSet)
  have hrestrict : ∑ c ∈ S_c, ∏ i : Fin m, PowerSeries.coeff (c i) (ASeries N) =
      ∑ c ∈ S_sq, (-1 : ℤ) ^ n := by
    have hsub : ∑ c ∈ S_c, ∏ i : Fin m, PowerSeries.coeff (c i) (ASeries N) =
        ∑ c ∈ S_sq, ∏ i : Fin m, PowerSeries.coeff (c i) (ASeries N) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro c hc hnot
      simp only [S_sq, Finset.mem_filter, not_and] at hnot
      have hbad := hnot hc
      push Not at hbad
      obtain ⟨i, hi⟩ := hbad
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hterm, ite_eq_right hi]
    rw [hsub]
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only [S_sq, S_c, Finset.mem_filter] at hc
    have hprod : ∏ i : Fin m, PowerSeries.coeff (c i) (ASeries N) = ∏ i : Fin m, (-1 : ℤ) ^ (c i) :=
      Finset.prod_congr rfl fun i _ => by rw [hterm, ite_eq_left (hc.2 i)]
    rw [hprod, Finset.prod_pow_eq_pow_sum, hc.1.2]
  rw [hrestrict, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  -- Bijection between S_sq and rCount m n finset!
  unfold rCount
  symm
  refine Finset.card_bij (fun a _ i => a i ^ 2) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at ha
    simp only [S_sq, S_c, SqSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_image, Finset.mem_Icc]
    refine ⟨⟨fun i => ?_, ha.2⟩, fun i => ⟨a i, ⟨(ha.1 i).1, by have := (ha.1 i).2; omega⟩, rfl⟩⟩
    have hle : a i ^ 2 ≤ n := by
      rw [← ha.2]; exact Finset.single_le_sum (f := fun j => a j ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · intro a1 _ a2 _ heq
    ext i
    have hi : a1 i ^ 2 = a2 i ^ 2 := congrFun heq i
    nlinarith
  · intro c hc
    simp only [S_sq, S_c, SqSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_image, Finset.mem_Icc] at hc
    refine ⟨fun i => Nat.sqrt (c i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      have hsq : ∀ i, Nat.sqrt (c i) ^ 2 = c i := by
        intro i
        obtain ⟨a, _, ha⟩ := hc.2 i
        rw [← ha, show Nat.sqrt (a ^ 2) = a by rw [sq, Nat.sqrt_eq]]
      refine ⟨fun i => ?_, by simp_rw [hsq]; exact hc.1.2⟩
      obtain ⟨a, ⟨ha1, _⟩, ha⟩ := hc.2 i
      have hrt : Nat.sqrt (c i) = a := by rw [← ha, sq, Nat.sqrt_eq]
      have hale : a ≤ n := by
        have : a ^ 2 ≤ n := by
          rw [ha, ← hc.1.2]
          exact Finset.single_le_sum (f := fun j => c j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        nlinarith
      rw [hrt]; exact ⟨ha1, hale⟩
    · ext i
      obtain ⟨a, _, ha⟩ := hc.2 i
      dsimp only
      rw [← ha, show Nat.sqrt (a ^ 2) = a by rw [sq, Nat.sqrt_eq]]

private lemma PSeries_eq_one_add_four_Y (N : ℕ) :
    ∃ E : PowerSeries ℤ, PSeries N = 1 + 4 * (BSeries N + 4 * E) := by
  unfold PSeries BSeries
  -- Prove by induction on any Finset s: ∏ j ∈ s, (1 + 4 x_j) = 1 + 4 (∑ j ∈ s, x_j + 4 E)
  suffices h : ∀ (s : Finset ℕ) (x : ℕ → PowerSeries ℤ),
      ∃ E : PowerSeries ℤ, ∏ j ∈ s, (1 + 4 * x j) = 1 + 4 * ((∑ j ∈ s, x j) + 4 * E) by
    obtain ⟨E, hE⟩ := h (Finset.Icc 1 N) (fun j => (PowerSeries.X : PowerSeries ℤ) ^ j * invOneSubX j)
    refine ⟨E, ?_⟩
    simpa [mul_assoc] using hE
  intro s x
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s has ih =>
    obtain ⟨E, hE⟩ := ih
    rw [Finset.prod_insert has, Finset.sum_insert has, hE]
    refine ⟨E + x a * (∑ j ∈ s, x j) + 4 * x a * E, ?_⟩
    ring

/-- **Master Congruence (a) (`arXiv:2612.30858`, Proposition 3.3 / eq. (17))**:
For all `k ≥ 1`, `N ≥ 1`, with `α = ν_2(k)`:
`Mk k N ≡ (-1)^N (2k r_1(N) + 4 C(k,2) r_2(N) + 16 C(k,4) r_4(N)) + 4k d(N) [ZMOD 2^(α+3)]`. -/
theorem master_congruence_a {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    Mk k N ≡
      (-1 : ℤ) ^ N * (2 * (k : ℤ) * (rCount 1 N : ℤ) +
        4 * (Nat.choose k 2 : ℤ) * (rCount 2 N : ℤ) +
        16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ)) +
      4 * (k : ℤ) * (N.divisors.card : ℤ)
      [ZMOD (2 ^ (padicValNat 2 k + 3) : ℤ)] := by
  set α := padicValNat 2 k
  set M : ℤ := 2 ^ (α + 3)
  have hMk : Mk k N = PowerSeries.coeff N ((phiNeg N) ^ k * (PSeries N) ^ k) := by
    rw [Mk_eq_coeff_M1Series_pow, ← mul_pow]
    exact eqMod_pow (eqMod_M1Series_phi_mul_P N) k N le_rfl
  rw [hMk]
  -- Expand phiNeg N ^ k = (1 + 2 A)^k = 1 + U
  have hphi : (phiNeg N) ^ k = ∑ m ∈ Finset.range (k + 1),
      (PowerSeries.C ((2 : ℤ) ^ m * (Nat.choose k m : ℤ))) * (ASeries N) ^ m := by
    unfold phiNeg
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, mul_pow, show (2 : PowerSeries ℤ) ^ m = PowerSeries.C ((2 : ℤ) ^ m) by
      simp [map_pow]]
    simp only [map_mul, map_natCast, map_pow]
    ring
  -- Show U = (phiNeg N)^k - 1 has every coeff divisible by 2^(α+1), and mod 2^(α+3) equals terms m=1,2,4!
  let U : PowerSeries ℤ := (phiNeg N) ^ k - 1
  have hU_dvd : ∀ n, ((2 : ℤ) ^ (α + 1)) ∣ PowerSeries.coeff n U := by
    intro n
    dsimp only [U]
    rw [hphi, Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_zero, mul_one, map_one, add_sub_cancel_right, map_sum]
    refine Finset.dvd_sum fun m _ => ?_
    rw [PowerSeries.coeff_C_mul]
    apply dvd_mul_of_dvd_left
    have hnat : 2 ^ (α + 1) ∣ 2 ^ (m + 1) * Nat.choose k (m + 1) := by
      have hv := padicValNat_two_lt (m + 1) (by omega)
      have h1 := two_pow_dvd_mul_choose (k := k) (m := m + 1) (e := m + 1) hk (by omega) (by omega)
      exact dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h1
    exact_mod_cast hnat
  have hU_mod : PowerSeries.coeff N U ≡
      2 * (k : ℤ) * PowerSeries.coeff N (ASeries N) +
      4 * (Nat.choose k 2 : ℤ) * PowerSeries.coeff N (ASeries N ^ 2) +
      16 * (Nat.choose k 4 : ℤ) * PowerSeries.coeff N (ASeries N ^ 4) [ZMOD M] := by
    dsimp only [U]
    rw [hphi, Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_zero, mul_one, map_one, add_sub_cancel_right, map_sum]
    -- Show coeff N of sum over m ∈ range k of C(2^(m+1) * C(k, m+1)) * A^(m+1) ≡ m=0,1,3 terms mod M
    have hzero_term : ∀ m ∈ Finset.range k, m ≠ 0 → m ≠ 1 → m ≠ 3 →
        PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
          ASeries N ^ (m + 1)) ≡ 0 [ZMOD M] := by
      intro m _ h0 h1 h3
      rw [PowerSeries.coeff_C_mul, Int.modEq_zero_iff_dvd]
      apply dvd_mul_of_dvd_left
      by_cases h2 : m = 2
      · subst h2
        have hnat := dvd_eight_mul_choose_three hk
        dsimp only [M, α]; norm_num
        exact_mod_cast hnat
      · have h5 : 5 ≤ m + 1 := by omega
        have hnat := dvd_trans (Nat.pow_dvd_pow 2 (show α + 3 ≤ α + 4 by omega))
          (dvd_two_pow_mul_choose_ge_five hk h5)
        dsimp only [M, α]
        exact_mod_cast hnat
    have hsum_reduce : ∑ m ∈ Finset.range k,
        PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
          ASeries N ^ (m + 1)) ≡
        ∑ m ∈ ({0, 1, 3} : Finset ℕ),
          if m < k then
            PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
              ASeries N ^ (m + 1))
          else 0 [ZMOD M] := by
      have hfilt : ∑ m ∈ Finset.range k,
          PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
            ASeries N ^ (m + 1)) ≡
          ∑ m ∈ (Finset.range k).filter (fun m => m = 0 ∨ m = 1 ∨ m = 3),
          PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
            ASeries N ^ (m + 1)) [ZMOD M] := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range k) (fun m => m = 0 ∨ m = 1 ∨ m = 3)]
        have hrest : ∑ m ∈ (Finset.range k).filter (fun m => ¬ (m = 0 ∨ m = 1 ∨ m = 3)),
            PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
              ASeries N ^ (m + 1)) ≡ 0 [ZMOD M] := by
          rw [Int.modEq_zero_iff_dvd]
          refine Finset.dvd_sum fun m hm => ?_
          simp only [Finset.mem_filter, Finset.mem_range, not_or] at hm
          exact Int.modEq_zero_iff_dvd.mp (hzero_term m (Finset.mem_range.mpr hm.1) hm.2.1 hm.2.2.1 hm.2.2.2)
        exact (Int.ModEq.add_left _ hrest).trans (by rw [add_zero])
      have hEq1 : ∑ m ∈ (Finset.range k).filter (fun m => m = 0 ∨ m = 1 ∨ m = 3),
          PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
            ASeries N ^ (m + 1)) =
          ∑ m ∈ ({0, 1, 3} : Finset ℕ),
            if m < k then
              PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
                ASeries N ^ (m + 1))
            else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext m
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rwa [hEq1] at hfilt
    have hEq2 : (∑ m ∈ ({0, 1, 3} : Finset ℕ),
        if m < k then
          PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
            ASeries N ^ (m + 1))
        else 0) =
        2 * (k : ℤ) * PowerSeries.coeff N (ASeries N) +
        4 * (Nat.choose k 2 : ℤ) * PowerSeries.coeff N (ASeries N ^ 2) +
        16 * (Nat.choose k 4 : ℤ) * PowerSeries.coeff N (ASeries N ^ 4) := by
      have h013 : ({0, 1, 3} : Finset ℕ).sum (fun m =>
          if m < k then PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
            ASeries N ^ (m + 1)) else 0) =
          (if 0 < k then 2 * (k : ℤ) * PowerSeries.coeff N (ASeries N) else 0) +
          (if 1 < k then 4 * (Nat.choose k 2 : ℤ) * PowerSeries.coeff N (ASeries N ^ 2) else 0) +
          (if 3 < k then 16 * (Nat.choose k 4 : ℤ) * PowerSeries.coeff N (ASeries N ^ 4) else 0) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [PowerSeries.coeff_C_mul, Nat.reduceAdd, Nat.choose_one_right, pow_one,
          show (2 : ℤ) ^ 2 = 4 by norm_num, show (2 : ℤ) ^ 4 = 16 by norm_num]
        ring
      rw [h013]
      have h0 : 0 < k := by omega
      rw [ite_eq_left h0]
      congr 1
      · congr 1
        split_ifs with h1
        · rfl
        · have : Nat.choose k 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [this]
      · split_ifs with h3
        · rfl
        · have : Nat.choose k 4 = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [this]
    rwa [hEq2] at hsum_reduce
  -- Expand PSeries N ^ k = (1 + 4 Y)^k = 1 + V
  obtain ⟨E, hPE⟩ := PSeries_eq_one_add_four_Y N
  let Y : PowerSeries ℤ := BSeries N + 4 * E
  have hP : (PSeries N) ^ k = ∑ m ∈ Finset.range (k + 1),
      (PowerSeries.C ((4 : ℤ) ^ m * (Nat.choose k m : ℤ))) * Y ^ m := by
    rw [hPE, add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, mul_pow, show (4 : PowerSeries ℤ) ^ m = PowerSeries.C ((4 : ℤ) ^ m) by
      simp [map_pow]]
    simp only [map_mul, map_natCast, map_pow]
    ring
  let V : PowerSeries ℤ := (PSeries N) ^ k - 1
  have hV_dvd : ∀ n, ((2 : ℤ) ^ (α + 2)) ∣ PowerSeries.coeff n V := by
    intro n
    dsimp only [V]
    rw [hP, Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_zero, mul_one, map_one, add_sub_cancel_right, map_sum]
    refine Finset.dvd_sum fun m _ => ?_
    rw [PowerSeries.coeff_C_mul]
    apply dvd_mul_of_dvd_left
    have hnat : 2 ^ (α + 2) ∣ 4 ^ (m + 1) * Nat.choose k (m + 1) := by
      have hv := padicValNat_two_lt (m + 1) (by omega)
      have h4eq : (4 : ℕ) ^ (m + 1) = 2 ^ (2 * (m + 1)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
      rw [h4eq]
      have h1 := two_pow_dvd_mul_choose (k := k) (m := m + 1) (e := 2 * (m + 1)) hk (by omega) (by omega)
      exact dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h1
    exact_mod_cast hnat
  have hV_mod : PowerSeries.coeff N V ≡ 4 * (k : ℤ) * PowerSeries.coeff N (BSeries N) [ZMOD M] := by
    dsimp only [V]
    rw [hP, Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_zero, mul_one, map_one, add_sub_cancel_right, map_sum]
    cases k with
    | zero => omega
    | succ k' =>
      rw [Finset.sum_range_succ']
      have hrest : ∑ m ∈ Finset.range k',
          PowerSeries.coeff N (PowerSeries.C ((4 : ℤ) ^ (m + 2) * (Nat.choose (k' + 1) (m + 2) : ℤ)) *
            Y ^ (m + 2)) ≡ 0 [ZMOD M] := by
        rw [Int.modEq_zero_iff_dvd]
        refine Finset.dvd_sum fun m _ => ?_
        rw [PowerSeries.coeff_C_mul]
        apply dvd_mul_of_dvd_left
        by_cases hm0 : m = 0
        · subst hm0
          have hnat := dvd_sixteen_mul_choose_two hk
          dsimp only [M, α]; norm_num
          exact_mod_cast hnat
        · have hnat := dvd_trans (Nat.pow_dvd_pow 2 (show α + 3 ≤ α + 5 by omega))
            (dvd_four_pow_mul_choose_ge_three hk (show 3 ≤ m + 2 by omega))
          dsimp only [M, α]
          exact_mod_cast hnat
      have hfirst : PowerSeries.coeff N (PowerSeries.C ((4 : ℤ) ^ 1 * (Nat.choose (k' + 1) 1 : ℤ)) * Y ^ 1) ≡
          4 * ((k' + 1 : ℕ) : ℤ) * PowerSeries.coeff N (BSeries N) [ZMOD M] := by
        simp only [pow_one, Nat.choose_one_right, PowerSeries.coeff_C_mul, Y, map_add,
          show (4 : PowerSeries ℤ) * E = PowerSeries.C 4 * E by rfl]
        rw [mul_add]
        have hE_zero : 4 * ((k' + 1 : ℕ) : ℤ) * (4 * PowerSeries.coeff N E) ≡ 0 [ZMOD M] := by
          rw [Int.modEq_zero_iff_dvd]
          have hk_dvd : (2 : ℤ) ^ α ∣ ((k' + 1 : ℕ) : ℤ) := by
            exact_mod_cast two_pow_padicValNat_dvd (by omega : k' + 1 ≠ 0)
          rcases hk_dvd with ⟨q, hq⟩
          refine ⟨2 * q * PowerSeries.coeff N E, ?_⟩
          dsimp only [M]
          rw [hq, pow_add]; ring
        exact (Int.ModEq.add_left _ hE_zero).trans (by rw [add_zero])
      simpa using Int.ModEq.add hrest hfirst
  -- Combine (1 + U) * (1 + V) = 1 + U + V + U * V, where 2^(2α+3) ∣ U * V and 2^(α+3) ∣ 2^(2α+3)!
  have hprod : (phiNeg N) ^ k * (PSeries N) ^ k = 1 + U + V + U * V := by
    dsimp only [U, V]; ring
  rw [hprod, map_add, map_add, map_add, PowerSeries.coeff_one, ite_eq_right (by omega : N ≠ 0), zero_add]
  have hUV : PowerSeries.coeff N (U * V) ≡ 0 [ZMOD M] := by
    rw [PowerSeries.coeff_mul, Int.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun p _ => ?_
    have h1 := hU_dvd p.1
    have h2 := hV_dvd p.2
    have hmul := mul_dvd_mul h1 h2
    have hpow : M ∣ (2 : ℤ) ^ (α + 1) * (2 : ℤ) ^ (α + 2) := by
      dsimp only [M]
      rw [← pow_add]
      exact pow_dvd_pow 2 (by omega)
    exact dvd_trans hpow hmul
  have hcomb : PowerSeries.coeff N U + PowerSeries.coeff N V + PowerSeries.coeff N (U * V) ≡
      (2 * (k : ℤ) * PowerSeries.coeff N (ASeries N) +
        4 * (Nat.choose k 2 : ℤ) * PowerSeries.coeff N (ASeries N ^ 2) +
        16 * (Nat.choose k 4 : ℤ) * PowerSeries.coeff N (ASeries N ^ 4)) +
      4 * (k : ℤ) * PowerSeries.coeff N (BSeries N) + 0 [ZMOD M] :=
    (hU_mod.add hV_mod).add hUV
  have hEq3 : ((2 * (k : ℤ) * PowerSeries.coeff N (ASeries N) +
        4 * (Nat.choose k 2 : ℤ) * PowerSeries.coeff N (ASeries N ^ 2) +
        16 * (Nat.choose k 4 : ℤ) * PowerSeries.coeff N (ASeries N ^ 4)) +
      4 * (k : ℤ) * PowerSeries.coeff N (BSeries N) + 0) =
      (-1 : ℤ) ^ N * (2 * (k : ℤ) * (rCount 1 N : ℤ) +
        4 * (Nat.choose k 2 : ℤ) * (rCount 2 N : ℤ) +
        16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ)) +
      4 * (k : ℤ) * (N.divisors.card : ℤ) := by
    have hA1 := coeff_ASeries_pow N 1 N le_rfl
    have hA2 := coeff_ASeries_pow N 2 N le_rfl
    have hA4 := coeff_ASeries_pow N 4 N le_rfl
    rw [pow_one] at hA1
    rw [hA1, hA2, hA4, coeff_BSeries hN le_rfl]
    ring
  rwa [hEq3] at hcomb

/-- **Master Congruence (b) (`arXiv:2612.30858`, Proposition 3.3 / eq. (18))**:
For `k ≥ 1` with `α = ν_2(k) ≥ 1`, and `N ≥ 1`:
`Mk k N ≡ (-1)^N (2k r_1 + 4 C(k,2) r_2 + 8 C(k,3) r_3 + 16 C(k,4) r_4) + 4k d(N) + 16 C(k,2) d(N/2) [ZMOD 2^(α+4)]`. -/
theorem master_congruence_b {k N : ℕ} (hk : 1 ≤ k) (hα : 1 ≤ padicValNat 2 k) (hN : 1 ≤ N) :
    Mk k N ≡
      (-1 : ℤ) ^ N * (2 * (k : ℤ) * (rCount 1 N : ℤ) +
        4 * (Nat.choose k 2 : ℤ) * (rCount 2 N : ℤ) +
        8 * (Nat.choose k 3 : ℤ) * (rCount 3 N : ℤ) +
        16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ)) +
      4 * (k : ℤ) * (N.divisors.card : ℤ) +
      16 * (Nat.choose k 2 : ℤ) * (if 2 ∣ N then ((N / 2).divisors.card : ℤ) else 0)
      [ZMOD (2 ^ (padicValNat 2 k + 4) : ℤ)] := by
  set α := padicValNat 2 k
  set M : ℤ := 2 ^ (α + 4)
  have hMk : Mk k N = PowerSeries.coeff N ((phiNeg N) ^ k * (PSeries N) ^ k) := by
    rw [Mk_eq_coeff_M1Series_pow, ← mul_pow]
    exact eqMod_pow (eqMod_M1Series_phi_mul_P N) k N le_rfl
  rw [hMk]
  have hphi : (phiNeg N) ^ k = ∑ m ∈ Finset.range (k + 1),
      (PowerSeries.C ((2 : ℤ) ^ m * (Nat.choose k m : ℤ))) * (ASeries N) ^ m := by
    unfold phiNeg
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, mul_pow, show (2 : PowerSeries ℤ) ^ m = PowerSeries.C ((2 : ℤ) ^ m) by
      simp [map_pow]]
    simp only [map_mul, map_natCast, map_pow]; ring
  let U : PowerSeries ℤ := (phiNeg N) ^ k - 1
  have hU_dvd : ∀ n, ((2 : ℤ) ^ (α + 1)) ∣ PowerSeries.coeff n U := by
    intro n
    dsimp only [U]
    rw [hphi, Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_zero, mul_one, map_one, add_sub_cancel_right, map_sum]
    refine Finset.dvd_sum fun m _ => ?_
    rw [PowerSeries.coeff_C_mul]
    apply dvd_mul_of_dvd_left
    have hv := padicValNat_two_lt (m + 1) (by omega)
    have h1 := two_pow_dvd_mul_choose (k := k) (m := m + 1) (e := m + 1) hk (by omega) (by omega)
    exact_mod_cast dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h1
  have hU_mod : PowerSeries.coeff N U ≡
      2 * (k : ℤ) * PowerSeries.coeff N (ASeries N) +
      4 * (Nat.choose k 2 : ℤ) * PowerSeries.coeff N (ASeries N ^ 2) +
      8 * (Nat.choose k 3 : ℤ) * PowerSeries.coeff N (ASeries N ^ 3) +
      16 * (Nat.choose k 4 : ℤ) * PowerSeries.coeff N (ASeries N ^ 4) [ZMOD M] := by
    dsimp only [U]
    rw [hphi, Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_zero, mul_one, map_one, add_sub_cancel_right, map_sum]
    have hfilt : ∑ m ∈ Finset.range k,
        PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
          ASeries N ^ (m + 1)) ≡
        ∑ m ∈ (Finset.range k).filter (fun m => m < 4),
        PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
          ASeries N ^ (m + 1)) [ZMOD M] := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range k) (fun m => m < 4)]
      have hrest : ∑ m ∈ (Finset.range k).filter (fun m => ¬ (m < 4)),
          PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
            ASeries N ^ (m + 1)) ≡ 0 [ZMOD M] := by
        rw [Int.modEq_zero_iff_dvd]
        refine Finset.dvd_sum fun m hm => ?_
        simp only [Finset.mem_filter] at hm
        rw [PowerSeries.coeff_C_mul]
        apply dvd_mul_of_dvd_left
        dsimp only [M, α]
        exact_mod_cast dvd_two_pow_mul_choose_ge_five hk (m := m + 1) (by omega)
      exact (Int.ModEq.add_left _ hrest).trans (by rw [add_zero])
    have hEq_U : ∑ m ∈ (Finset.range k).filter (fun m => m < 4),
        PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
          ASeries N ^ (m + 1)) =
        2 * (k : ℤ) * PowerSeries.coeff N (ASeries N) +
        4 * (Nat.choose k 2 : ℤ) * PowerSeries.coeff N (ASeries N ^ 2) +
        8 * (Nat.choose k 3 : ℤ) * PowerSeries.coeff N (ASeries N ^ 3) +
        16 * (Nat.choose k 4 : ℤ) * PowerSeries.coeff N (ASeries N ^ 4) := by
      have hset : (Finset.range k).filter (fun m => m < 4) = ({0, 1, 2, 3} : Finset ℕ).filter (fun m => m < k) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hset, Finset.sum_filter]
      have h0123 : ({0, 1, 2, 3} : Finset ℕ).sum (fun m =>
          if m < k then PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
            ASeries N ^ (m + 1)) else 0) =
          (if 0 < k then 2 * (k : ℤ) * PowerSeries.coeff N (ASeries N) else 0) +
          (if 1 < k then 4 * (Nat.choose k 2 : ℤ) * PowerSeries.coeff N (ASeries N ^ 2) else 0) +
          (if 2 < k then 8 * (Nat.choose k 3 : ℤ) * PowerSeries.coeff N (ASeries N ^ 3) else 0) +
          (if 3 < k then 16 * (Nat.choose k 4 : ℤ) * PowerSeries.coeff N (ASeries N ^ 4) else 0) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        simp only [PowerSeries.coeff_C_mul, Nat.reduceAdd, Nat.choose_one_right, pow_one,
          show (2 : ℤ) ^ 2 = 4 by norm_num, show (2 : ℤ) ^ 3 = 8 by norm_num,
          show (2 : ℤ) ^ 4 = 16 by norm_num]
        ring
      rw [h0123, ite_eq_left (by omega)]
      congr 1
      · congr 1
        · congr 1
          split_ifs with h1
          · rfl
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        · split_ifs with h2
          · rfl
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      · split_ifs with h3
        · rfl
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rwa [hEq_U] at hfilt
  obtain ⟨E, hPE⟩ := PSeries_eq_one_add_four_Y N
  let Y : PowerSeries ℤ := BSeries N + 4 * E
  have hP : (PSeries N) ^ k = ∑ m ∈ Finset.range (k + 1),
      (PowerSeries.C ((4 : ℤ) ^ m * (Nat.choose k m : ℤ))) * Y ^ m := by
    rw [hPE, add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, mul_pow, show (4 : PowerSeries ℤ) ^ m = PowerSeries.C ((4 : ℤ) ^ m) by
      simp [map_pow]]
    simp only [map_mul, map_natCast, map_pow]; ring
  let V : PowerSeries ℤ := (PSeries N) ^ k - 1
  have hV_dvd : ∀ n, ((2 : ℤ) ^ (α + 2)) ∣ PowerSeries.coeff n V := by
    intro n
    dsimp only [V]
    rw [hP, Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_zero, mul_one, map_one, add_sub_cancel_right, map_sum]
    refine Finset.dvd_sum fun m _ => ?_
    rw [PowerSeries.coeff_C_mul]
    apply dvd_mul_of_dvd_left
    have hv := padicValNat_two_lt (m + 1) (by omega)
    have h4eq : (4 : ℕ) ^ (m + 1) = 2 ^ (2 * (m + 1)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    have h1 := two_pow_dvd_mul_choose (k := k) (m := m + 1) (e := 2 * (m + 1)) hk (by omega) (by omega)
    rw [← h4eq] at h1
    exact_mod_cast dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h1
  have hk2 : 2 ≤ k := by
    have : 2 ∣ k := dvd_trans (Nat.pow_dvd_pow 2 hα) (two_pow_padicValNat_dvd (by omega))
    exact Nat.le_of_dvd (by omega) this
  have hV_mod : PowerSeries.coeff N V ≡
      4 * (k : ℤ) * PowerSeries.coeff N (BSeries N) +
      16 * (Nat.choose k 2 : ℤ) * (if 2 ∣ N then ((N / 2).divisors.card : ℤ) else 0) [ZMOD M] := by
    dsimp only [V]
    rw [hP, Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_zero, mul_one, map_one, add_sub_cancel_right, map_sum]
    -- Split off m = 0, m = 1; all m ≥ 2 have 2^(α+5) ∣ 4^(m+1) * C(k, m+1)
    have hfilt : ∑ m ∈ Finset.range k,
        PowerSeries.coeff N (PowerSeries.C ((4 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
          Y ^ (m + 1)) ≡
        ∑ m ∈ (Finset.range k).filter (fun m => m < 2),
        PowerSeries.coeff N (PowerSeries.C ((4 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
          Y ^ (m + 1)) [ZMOD M] := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range k) (fun m => m < 2)]
      have hrest : ∑ m ∈ (Finset.range k).filter (fun m => ¬ (m < 2)),
          PowerSeries.coeff N (PowerSeries.C ((4 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
            Y ^ (m + 1)) ≡ 0 [ZMOD M] := by
        rw [Int.modEq_zero_iff_dvd]
        refine Finset.dvd_sum fun m hm => ?_
        simp only [Finset.mem_filter] at hm
        rw [PowerSeries.coeff_C_mul]
        apply dvd_mul_of_dvd_left
        dsimp only [M, α]
        exact_mod_cast dvd_trans (Nat.pow_dvd_pow 2 (show padicValNat 2 k + 4 ≤ padicValNat 2 k + 5 by omega))
          (dvd_four_pow_mul_choose_ge_three hk (m := m + 1) (by omega))
      exact (Int.ModEq.add_left _ hrest).trans (by rw [add_zero])
    have hset : (Finset.range k).filter (fun m => m < 2) = {0, 1} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hset] at hfilt
    have h01 : ∑ m ∈ ({0, 1} : Finset ℕ),
        PowerSeries.coeff N (PowerSeries.C ((4 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) *
          Y ^ (m + 1)) =
        4 * (k : ℤ) * PowerSeries.coeff N Y + 16 * (Nat.choose k 2 : ℤ) * PowerSeries.coeff N (Y ^ 2) := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [PowerSeries.coeff_C_mul, Nat.reduceAdd, Nat.choose_one_right, pow_one,
        show (4 : ℤ) ^ 2 = 16 by norm_num]
    rw [h01] at hfilt
    refine hfilt.trans (Int.ModEq.add ?_ ?_)
    · dsimp only [Y]
      rw [map_add, show (4 : PowerSeries ℤ) * E = PowerSeries.C 4 * E by rfl,
        PowerSeries.coeff_C_mul, mul_add]
      have hE0 : 4 * (k : ℤ) * (4 * PowerSeries.coeff N E) ≡ 0 [ZMOD M] := by
        rw [Int.modEq_zero_iff_dvd]
        have hk_dvd : (2 : ℤ) ^ α ∣ (k : ℤ) := by
          exact_mod_cast two_pow_padicValNat_dvd (by omega : k ≠ 0)
        rcases hk_dvd with ⟨q, hq⟩
        refine ⟨q * PowerSeries.coeff N E, ?_⟩
        dsimp only [M]; rw [hq, pow_add]; ring
      exact (Int.ModEq.add_left _ hE0).trans (by rw [add_zero])
    · -- 16 C(k,2) * coeff N (Y^2) ≡ 16 C(k,2) * (if 2 ∣ N then d(N/2) else 0) [ZMOD M]
      have hY2 : PowerSeries.coeff N (Y ^ 2) ≡ (if 2 ∣ N then ((N / 2).divisors.card : ℤ) else 0) [ZMOD 2] := by
        have hYsq : Y ^ 2 = BSeries N ^ 2 + 8 * BSeries N * E + 16 * E ^ 2 := by dsimp only [Y]; ring
        rw [hYsq, map_add, map_add,
          show (8 : PowerSeries ℤ) * BSeries N * E = PowerSeries.C 8 * (BSeries N * E) by
            simp [mul_assoc],
          show (16 : PowerSeries ℤ) * E ^ 2 = PowerSeries.C 16 * E ^ 2 by rfl,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
        have h8 : 8 * PowerSeries.coeff N (BSeries N * E) ≡ 0 [ZMOD 2] := by rw [Int.ModEq]; omega
        have h16 : 16 * PowerSeries.coeff N (E ^ 2) ≡ 0 [ZMOD 2] := by rw [Int.ModEq]; omega
        have hB := coeff_BSeries_sq_mod_two hN le_rfl
        simpa using (hB.add h8).add h16
      have h16_dvd : (2 : ℤ) ^ (α + 3) ∣ 16 * (Nat.choose k 2 : ℤ) := by
        exact_mod_cast dvd_sixteen_mul_choose_two hk
      rcases h16_dvd with ⟨q, hq⟩
      rw [hq]
      rw [Int.modEq_iff_dvd] at hY2 ⊢
      rcases hY2 with ⟨r, hr⟩
      refine ⟨q * r, ?_⟩
      dsimp only [M]
      symm
      calc (2 : ℤ) ^ (α + 4) * (q * r) = (2 : ℤ) ^ (α + 3) * q * (2 * r) := by rw [pow_succ]; ring
        _ = (2 : ℤ) ^ (α + 3) * q * ((if 2 ∣ N then ↑(N / 2).divisors.card else 0) -
              PowerSeries.coeff N (Y ^ 2)) := by rw [← hr]
        _ = _ := by ring
  have hprod : (phiNeg N) ^ k * (PSeries N) ^ k = 1 + U + V + U * V := by dsimp only [U, V]; ring
  rw [hprod, map_add, map_add, map_add, PowerSeries.coeff_one, ite_eq_right (by omega : N ≠ 0), zero_add]
  have hUV : PowerSeries.coeff N (U * V) ≡ 0 [ZMOD M] := by
    rw [PowerSeries.coeff_mul, Int.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun p _ => ?_
    have hmul := mul_dvd_mul (hU_dvd p.1) (hV_dvd p.2)
    have hpow : M ∣ (2 : ℤ) ^ (α + 1) * (2 : ℤ) ^ (α + 2) := by
      dsimp only [M]; rw [← pow_add]; exact pow_dvd_pow 2 (by omega)
    exact dvd_trans hpow hmul
  have hcomb := (hU_mod.add hV_mod).add hUV
  have hEq_comb :
      (2 * (k : ℤ) * PowerSeries.coeff N (ASeries N) +
        4 * (Nat.choose k 2 : ℤ) * PowerSeries.coeff N (ASeries N ^ 2) +
        8 * (Nat.choose k 3 : ℤ) * PowerSeries.coeff N (ASeries N ^ 3) +
        16 * (Nat.choose k 4 : ℤ) * PowerSeries.coeff N (ASeries N ^ 4)) +
      (4 * (k : ℤ) * PowerSeries.coeff N (BSeries N) +
        16 * (Nat.choose k 2 : ℤ) * (if 2 ∣ N then ((N / 2).divisors.card : ℤ) else 0)) + 0 =
      (-1 : ℤ) ^ N * (2 * (k : ℤ) * (rCount 1 N : ℤ) +
        4 * (Nat.choose k 2 : ℤ) * (rCount 2 N : ℤ) +
        8 * (Nat.choose k 3 : ℤ) * (rCount 3 N : ℤ) +
        16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ)) +
      4 * (k : ℤ) * (N.divisors.card : ℤ) +
      16 * (Nat.choose k 2 : ℤ) * (if 2 ∣ N then ((N / 2).divisors.card : ℤ) else 0) := by
    have hA1 := coeff_ASeries_pow N 1 N le_rfl
    have hA2 := coeff_ASeries_pow N 2 N le_rfl
    have hA3 := coeff_ASeries_pow N 3 N le_rfl
    have hA4 := coeff_ASeries_pow N 4 N le_rfl
    rw [pow_one] at hA1
    rw [hA1, hA2, hA3, hA4, coeff_BSeries hN le_rfl]
    ring
  rwa [hEq_comb] at hcomb

/-- **Lemma 2.1 (`arXiv:2612.30858` / Sarmah–Kalita)**:
For every `n ≥ 1`, `2 ∣ M1 n` and `(M1 n / 2) ≡ (-1)^(n-1) * rCount 1 n [ZMOD 4]`. -/
lemma M1_div_two_mod_four {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℤ) ∣ M1 n ∧ (M1 n / 2) ≡ (-1 : ℤ) ^ (n - 1) * (rCount 1 n : ℤ) [ZMOD 4] := by
  have hm := master_congruence_a (k := 1) (N := n) le_rfl hn
  rw [Mk_one] at hm
  have hv1 : padicValNat 2 1 = 0 := by simp
  rw [hv1] at hm
  simp only [Nat.cast_one, Nat.choose_eq_zero_of_lt (by decide : 1 < 2),
    Nat.choose_eq_zero_of_lt (by decide : 1 < 4), Nat.cast_zero, mul_zero, zero_mul, add_zero,
    mul_one, zero_add] at hm
  -- hm : M1 n ≡ (-1)^n * (2 * r1) + 4 * d(n) [ZMOD 8]
  have hdvd : (2 : ℤ) ∣ M1 n := by
    rw [Int.modEq_iff_dvd] at hm
    rcases hm with ⟨t, ht⟩
    refine ⟨(-1 : ℤ) ^ n * (rCount 1 n : ℤ) + 2 * (n.divisors.card : ℤ) - 4 * t, ?_⟩
    linarith
  refine ⟨hdvd, ?_⟩
  rcases hdvd with ⟨h, hh⟩
  have hdiv : M1 n / 2 = h := by omega
  rw [hdiv]
  rw [Int.modEq_iff_dvd] at hm ⊢
  rcases hm with ⟨t, ht⟩
  have hpar := rCount_one_mod_two_eq_divisors hn
  -- Since r1 % 2 = d(n) % 2, 2 * d(n) ≡ 2 * r1 [ZMOD 4], and (-1)^n * r1 + 2 * r1 ≡ (-1)^(n-1) * r1 [ZMOD 4]
  have hsign : (-1 : ℤ) ^ n + (-1 : ℤ) ^ (n - 1) = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [pow_succ]
  have hdiff : 2 * (((-1 : ℤ) ^ (n - 1) * (rCount 1 n : ℤ)) - h) =
      2 * ((-1 : ℤ) ^ (n - 1) * (rCount 1 n : ℤ) - (-1 : ℤ) ^ n * (rCount 1 n : ℤ) - 2 * (n.divisors.card : ℤ)) + 8 * t := by
    linarith
  have h8 : (8 : ℤ) ∣ 2 * ((-1 : ℤ) ^ (n - 1) * (rCount 1 n : ℤ) - (-1 : ℤ) ^ n * (rCount 1 n : ℤ) - 2 * (n.divisors.card : ℤ)) := by
    have heq : (-1 : ℤ) ^ (n - 1) * (rCount 1 n : ℤ) - (-1 : ℤ) ^ n * (rCount 1 n : ℤ) - 2 * (n.divisors.card : ℤ) =
        2 * ((-1 : ℤ) ^ (n - 1) * (rCount 1 n : ℤ) - (n.divisors.card : ℤ)) := by
      linear_combination -(rCount 1 n : ℤ) * hsign
    rw [heq]
    have hev : (2 : ℤ) ∣ ((-1 : ℤ) ^ (n - 1) * (rCount 1 n : ℤ) - (n.divisors.card : ℤ)) := by
      have h1 : (-1 : ℤ) ^ (n - 1) = 1 ∨ (-1 : ℤ) ^ (n - 1) = -1 := neg_one_pow_eq_or ℤ (n - 1)
      rcases h1 with hs | hs <;> (rw [hs]; omega)
    rcases hev with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    linarith
  rcases h8 with ⟨q, hq⟩
  refine ⟨q + t, ?_⟩
  linarith

/-- **Theorem 1.8 (second congruence, eq. (13))**:
`Mk k N ≡ k * M1 N + 4 * (-1)^N * C(k,2) * r_2(N) + 8 * C(k,3) * r_3(N) + 16 * C(k,4) * r_4(N) [ZMOD 2^(α+4)]`. -/
theorem orbits_congruence_four {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    Mk k N ≡
      (k : ℤ) * M1 N +
      4 * (-1 : ℤ) ^ N * (Nat.choose k 2 : ℤ) * (rCount 2 N : ℤ) +
      8 * (Nat.choose k 3 : ℤ) * (rCount 3 N : ℤ) +
      16 * (Nat.choose k 4 : ℤ) * (rCount 4 N : ℤ)
      [ZMOD (2 ^ (padicValNat 2 k + 4) : ℤ)] := by
  set α := padicValNat 2 k
  set M : ℤ := 2 ^ (α + 4)
  -- Write M1Series = 1 + 2 * H, where H = mk (fun n => if n = 0 then 0 else M1 n / 2)
  let H : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then 0 else M1 n / 2
  have hM1_eq : M1Series = 1 + 2 * H := by
    ext n
    rw [coeff_M1Series, map_add, PowerSeries.coeff_one,
      show (2 : PowerSeries ℤ) * H = PowerSeries.C 2 * H by rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    by_cases hn0 : n = 0
    · subst hn0; simp [M1_zero]
    · simp only [hn0, ↓reduceIte, zero_add]
      have hdvd := (M1_div_two_mod_four (show 1 ≤ n by omega)).1
      rcases hdvd with ⟨q, hq⟩
      omega
  -- Write H = -ASeries N + 4 * C_rem (up to X^N)
  let Crem : PowerSeries ℤ := PowerSeries.mk fun n =>
    if n = 0 then 0 else (M1 n / 2 - (-1 : ℤ) ^ (n - 1) * (rCount 1 n : ℤ)) / 4
  have hH_eqMod : eqMod N H (-ASeries N + 4 * Crem) := by
    intro n hn
    rw [PowerSeries.coeff_mk, map_add, map_neg,
      show (4 : PowerSeries ℤ) * Crem = PowerSeries.C 4 * Crem by rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [↓reduceIte, mul_zero, add_zero]
      have hA0 : PowerSeries.coeff 0 (ASeries N) = 0 := by
        unfold ASeries; rw [map_sum]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [ite_eq_right (by nlinarith), mul_zero]
      rw [hA0, neg_zero]
    · simp only [hn0, ↓reduceIte]
      have hA1 := coeff_ASeries_pow N 1 n hn
      rw [pow_one] at hA1
      rw [hA1]
      have hsign : -((-1 : ℤ) ^ n) = (-1 : ℤ) ^ (n - 1) := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [pow_succ]; ring
      have h4 := (M1_div_two_mod_four (show 1 ≤ n by omega)).2
      rw [Int.modEq_iff_dvd] at h4
      rcases h4 with ⟨q, hq⟩
      have hsub : M1 n / 2 - (-1 : ℤ) ^ (n - 1) * (rCount 1 n : ℤ) = -4 * q := by linarith
      rw [hsub]
      have hdiv : (-4 * q) / 4 = -q := by omega
      rw [hdiv]
      linear_combination -(rCount 1 n : ℤ) * hsign - hq
  -- Expand Mk k N = coeff N ((1 + 2 H)^k)
  rw [Mk_eq_coeff_M1Series_pow, hM1_eq]
  have hexp : (1 + 2 * H) ^ k = ∑ m ∈ Finset.range (k + 1),
      (PowerSeries.C ((2 : ℤ) ^ m * (Nat.choose k m : ℤ))) * H ^ m := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, mul_pow, show (2 : PowerSeries ℤ) ^ m = PowerSeries.C ((2 : ℤ) ^ m) by
      simp [map_pow]]
    simp only [map_mul, map_natCast, map_pow]; ring
  rw [hexp, Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    pow_zero, mul_one, map_one, map_add, PowerSeries.coeff_one, ite_eq_right (by omega : N ≠ 0), add_zero,
    map_sum]
  -- Drop m ≥ 4 (i.e., degree m + 1 ≥ 5)
  have hfilt : ∑ m ∈ Finset.range k,
      PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) * H ^ (m + 1)) ≡
      ∑ m ∈ (Finset.range k).filter (fun m => m < 4),
      PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) * H ^ (m + 1)) [ZMOD M] := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range k) (fun m => m < 4)]
    have hrest : ∑ m ∈ (Finset.range k).filter (fun m => ¬ (m < 4)),
        PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) * H ^ (m + 1)) ≡
        0 [ZMOD M] := by
      rw [Int.modEq_zero_iff_dvd]
      refine Finset.dvd_sum fun m hm => ?_
      simp only [Finset.mem_filter] at hm
      rw [PowerSeries.coeff_C_mul]
      apply dvd_mul_of_dvd_left
      dsimp only [M, α]
      exact_mod_cast dvd_two_pow_mul_choose_ge_five hk (m := m + 1) (by omega)
    exact (Int.ModEq.add_left _ hrest).trans (by rw [add_zero])
  have hset : (Finset.range k).filter (fun m => m < 4) = ({0, 1, 2, 3} : Finset ℕ).filter (fun m => m < k) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hset, Finset.sum_filter] at hfilt
  have h0123 : ∑ m ∈ ({0, 1, 2, 3} : Finset ℕ),
      (if m < k then PowerSeries.coeff N (PowerSeries.C ((2 : ℤ) ^ (m + 1) * (Nat.choose k (m + 1) : ℤ)) * H ^ (m + 1)) else 0) =
      2 * (k : ℤ) * PowerSeries.coeff N H +
      4 * (Nat.choose k 2 : ℤ) * PowerSeries.coeff N (H ^ 2) +
      8 * (Nat.choose k 3 : ℤ) * PowerSeries.coeff N (H ^ 3) +
      16 * (Nat.choose k 4 : ℤ) * PowerSeries.coeff N (H ^ 4) := by
    have h0 : 0 < k := by omega
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [PowerSeries.coeff_C_mul, Nat.reduceAdd, h0, ↓reduceIte, Nat.choose_one_right, pow_one,
      show (2 : ℤ) ^ 2 = 4 by norm_num, show (2 : ℤ) ^ 3 = 8 by norm_num,
      show (2 : ℤ) ^ 4 = 16 by norm_num]
    have h1 : (if 1 < k then (4 : ℤ) * (Nat.choose k 2 : ℤ) * PowerSeries.coeff N (H ^ 2) else 0) =
        4 * (Nat.choose k 2 : ℤ) * PowerSeries.coeff N (H ^ 2) := by
      split_ifs with hlt; · rfl
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have h2 : (if 2 < k then (8 : ℤ) * (Nat.choose k 3 : ℤ) * PowerSeries.coeff N (H ^ 3) else 0) =
        8 * (Nat.choose k 3 : ℤ) * PowerSeries.coeff N (H ^ 3) := by
      split_ifs with hlt; · rfl
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have h3 : (if 3 < k then (16 : ℤ) * (Nat.choose k 4 : ℤ) * PowerSeries.coeff N (H ^ 4) else 0) =
        16 * (Nat.choose k 4 : ℤ) * PowerSeries.coeff N (H ^ 4) := by
      split_ifs with hlt; · rfl
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [h1, h2, h3]; ring
  rw [h0123] at hfilt
  refine hfilt.trans (((Int.ModEq.add (Int.ModEq.add ?_ ?_) ?_).add ?_))
  · -- m = 1: 2 * k * coeff N H = k * M1 N
    have hEq1 : 2 * (k : ℤ) * PowerSeries.coeff N H = (k : ℤ) * M1 N := by
      rw [PowerSeries.coeff_mk, ite_eq_right (by omega : N ≠ 0)]
      have hdvd := (M1_div_two_mod_four hN).1
      rcases hdvd with ⟨q, hq⟩
      have hdiv : M1 N / 2 = q := by omega
      rw [hdiv, hq]; ring
    rw [hEq1]
  · -- m = 2: 4 C(k,2) * coeff N (H^2) ≡ 4 (-1)^N C(k,2) r_2(N) [ZMOD M]
    have hH2 : PowerSeries.coeff N (H ^ 2) = PowerSeries.coeff N ((-ASeries N + 4 * Crem) ^ 2) :=
      eqMod_pow hH_eqMod 2 N le_rfl
    rw [hH2, show (-ASeries N + 4 * Crem) ^ 2 = ASeries N ^ 2 + 8 * (-ASeries N * Crem + 2 * Crem ^ 2) by ring,
      map_add, show (8 : PowerSeries ℤ) * _ = PowerSeries.C 8 * _ by rfl, PowerSeries.coeff_C_mul,
      coeff_ASeries_pow N 2 N le_rfl, mul_add]
    have hzero : 4 * (Nat.choose k 2 : ℤ) * (8 * PowerSeries.coeff N (-ASeries N * Crem + 2 * Crem ^ 2)) ≡ 0 [ZMOD M] := by
      rw [Int.modEq_zero_iff_dvd]
      have hd : (2 : ℤ) ^ (α + 1) ∣ 4 * (Nat.choose k 2 : ℤ) := by exact_mod_cast dvd_two_mul_choose_two hk
      rcases hd with ⟨q, hq⟩
      refine ⟨q * PowerSeries.coeff N (-ASeries N * Crem + 2 * Crem ^ 2), ?_⟩
      dsimp only [M]; rw [hq, show α + 4 = (α + 1) + 3 by omega, pow_add]; ring
    have heq : 4 * (Nat.choose k 2 : ℤ) * ((-1 : ℤ) ^ N * (rCount 2 N : ℤ)) =
        4 * (-1 : ℤ) ^ N * (Nat.choose k 2 : ℤ) * (rCount 2 N : ℤ) := by ring
    rw [heq]
    exact (Int.ModEq.add_left _ hzero).trans (by rw [add_zero])
  · -- m = 3: 8 C(k,3) * coeff N (H^3) ≡ 8 C(k,3) r_3(N) [ZMOD M]
    have hH3 : PowerSeries.coeff N (H ^ 3) = PowerSeries.coeff N ((-ASeries N + 4 * Crem) ^ 3) :=
      eqMod_pow hH_eqMod 3 N le_rfl
    have hcube : (-ASeries N + 4 * Crem) ^ 3 =
        -(ASeries N ^ 3) + 4 * (3 * ASeries N ^ 2 * Crem - 12 * ASeries N * Crem ^ 2 + 16 * Crem ^ 3) := by ring
    rw [hH3, hcube, map_add, map_neg, show (4 : PowerSeries ℤ) * _ = PowerSeries.C 4 * _ by rfl,
      PowerSeries.coeff_C_mul, coeff_ASeries_pow N 3 N le_rfl]
    have hd : (2 : ℤ) ^ (α + 3) ∣ 8 * (Nat.choose k 3 : ℤ) := by exact_mod_cast dvd_eight_mul_choose_three hk
    rcases hd with ⟨q, hq⟩
    rw [hq, Int.modEq_iff_dvd]
    have hdiff_even : (2 : ℤ) ∣ ((rCount 3 N : ℤ) - (-((-1 : ℤ) ^ N * (rCount 3 N : ℤ)) +
        4 * PowerSeries.coeff N (3 * ASeries N ^ 2 * Crem - 12 * ASeries N * Crem ^ 2 + 16 * Crem ^ 3))) := by
      have hs : (-1 : ℤ) ^ N = 1 ∨ (-1 : ℤ) ^ N = -1 := neg_one_pow_eq_or ℤ N
      rcases hs with h | h <;> (rw [h]; omega)
    rcases hdiff_even with ⟨r, hr⟩
    refine ⟨q * r, ?_⟩
    dsimp only [M]
    symm
    calc (2 : ℤ) ^ (α + 4) * (q * r) = (2 : ℤ) ^ (α + 3) * q * (2 * r) := by rw [pow_succ]; ring
      _ = _ := by rw [← hr]; ring
  · -- m = 4: 16 C(k,4) * coeff N (H^4) ≡ 16 C(k,4) r_4(N) [ZMOD M]
    have hH4 : PowerSeries.coeff N (H ^ 4) = PowerSeries.coeff N ((-ASeries N + 4 * Crem) ^ 4) :=
      eqMod_pow hH_eqMod 4 N le_rfl
    have hfour : (-ASeries N + 4 * Crem) ^ 4 =
        ASeries N ^ 4 + 4 * (-4 * ASeries N ^ 3 * Crem + 24 * ASeries N ^ 2 * Crem ^ 2 -
          64 * ASeries N * Crem ^ 3 + 64 * Crem ^ 4) := by ring
    rw [hH4, hfour, map_add, show (4 : PowerSeries ℤ) * _ = PowerSeries.C 4 * _ by rfl,
      PowerSeries.coeff_C_mul, coeff_ASeries_pow N 4 N le_rfl]
    have hd : (2 : ℤ) ^ (α + 2) ∣ 16 * (Nat.choose k 4 : ℤ) := by exact_mod_cast dvd_sixteen_mul_choose_four hk
    rcases hd with ⟨q, hq⟩
    rw [hq, Int.modEq_iff_dvd]
    have hdiff_four : (4 : ℤ) ∣ ((rCount 4 N : ℤ) - (((-1 : ℤ) ^ N * (rCount 4 N : ℤ)) +
        4 * PowerSeries.coeff N (-4 * ASeries N ^ 3 * Crem + 24 * ASeries N ^ 2 * Crem ^ 2 -
          64 * ASeries N * Crem ^ 3 + 64 * Crem ^ 4))) := by
      by_cases hev : Even N
      · have hs : (-1 : ℤ) ^ N = 1 := Even.neg_one_pow hev
        rw [hs]; omega
      · rw [Nat.not_even_iff_odd] at hev
        have hs : (-1 : ℤ) ^ N = -1 := Odd.neg_one_pow hev
        have hr4 : Even (rCount 4 N) := even_rCount_four_of_odd hev
        rcases hr4 with ⟨t, ht⟩
        rw [hs]; omega
    rcases hdiff_four with ⟨r, hr⟩
    refine ⟨q * r, ?_⟩
    dsimp only [M]
    symm
    calc (2 : ℤ) ^ (α + 4) * (q * r) = (2 : ℤ) ^ (α + 2) * q * (4 * r) := by
          rw [show α + 4 = (α + 2) + 2 by omega, pow_add]; ring
      _ = _ := by rw [← hr]; ring

end

end OverpartitionParityBias
