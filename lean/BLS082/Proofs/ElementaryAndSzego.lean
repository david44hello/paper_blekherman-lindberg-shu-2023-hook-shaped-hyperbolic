/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BLS082.Defs.Hyperbolic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Elementary Lemmas and Schur–Szegő Composition Simplicity (Lane B)

Proofs of Lemmas 2.1, 2.2, 2.3, and 2.4 (together with self-contained proofs of Descartes' Rule
of Signs, Szegő's Composition Theorem, and Hurwitz real-rootedness limit properties).
-/

public section

namespace BLS082

open Topology

/-! ### Section 1: Basic Polynomial, Rolle, and Real-Rootedness Tools -/

private lemma bls_mem_polyLe_iff {m : ℕ} {f : Polynomial ℝ} :
    f ∈ polyLe m ↔ f.natDegree ≤ m := by
  rw [polyLe, Polynomial.mem_degreeLT]
  by_cases hf : f = 0
  · subst hf; simp
  · rw [Polynomial.degree_eq_natDegree hf]
    exact_mod_cast Nat.lt_succ_iff

private lemma bls_mem_polyZeroSum_iff {m : ℕ} {f : Polynomial ℝ} :
    f ∈ polyZeroSum m ↔ f.natDegree ≤ m ∧ f.coeff (m - 1) = 0 := by
  simp only [polyZeroSum, Submodule.mem_inf, LinearMap.mem_ker, Polynomial.lcoeff_apply]
  exact and_congr_left (fun _ => bls_mem_polyLe_iff)

private lemma bls_rolle_between {p : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (ha : p.eval a = 0) (hb : p.eval b = 0) :
    ∃ c : ℝ, a < c ∧ c < b ∧ p.derivative.eval c = 0 := by
  obtain ⟨c, ⟨hac, hcb⟩, hc⟩ :=
    exists_deriv_eq_zero hab p.continuous.continuousOn (by rw [ha, hb])
  exact ⟨c, hac, hcb, by rwa [Polynomial.deriv] at hc⟩

private lemma rootMultiplicity_derivative_ge {p : Polynomial ℝ} (hp : p ≠ 0) (r : ℝ) :
    p.rootMultiplicity r - 1 ≤ p.derivative.rootMultiplicity r := by
  set m := p.rootMultiplicity r
  by_cases hm : m ≤ 1
  · omega
  · push Not at hm
    obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd p r
    have hder : p.derivative =
        (Polynomial.X - Polynomial.C r) ^ (m - 1) *
          (Polynomial.C (m : ℝ) * q + (Polynomial.X - Polynomial.C r) * q.derivative) := by
      conv_lhs => rw [hq]
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      have hm1 : (Polynomial.X - Polynomial.C r) ^ m =
          (Polynomial.X - Polynomial.C r) ^ (m - 1) * (Polynomial.X - Polynomial.C r) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hm1]
      simp only [Polynomial.C_eq_natCast]
      ring
    have hdeg_ge : 2 ≤ p.natDegree := by
      have hle : m ≤ p.natDegree :=
        (Polynomial.count_roots p ▸ Multiset.count_le_card r p.roots).trans (Polynomial.card_roots' p)
      omega
    have hder_ne : p.derivative ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Polynomial ℝ => f.coeff (p.natDegree - 1)) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega)] at hc
      have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      have hnat : ((p.natDegree - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      exact mul_ne_zero hlc hnat hc
    exact (Polynomial.le_rootMultiplicity_iff hder_ne).mpr ⟨_, hder⟩

private lemma card_roots_eq_sum_rootMultiplicity (p : Polynomial ℝ) :
    p.roots.card = ∑ x ∈ p.roots.toFinset, p.rootMultiplicity x := by
  classical
  by_cases hp : p = 0
  · subst hp; simp
  · rw [← Multiset.toFinset_sum_count_eq p.roots]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact Polynomial.count_roots p

private lemma card_roots_filter_pos_eq_sum (p : Polynomial ℝ) :
    (p.roots.filter (fun x : ℝ => 0 < x)).card =
      ∑ x ∈ p.roots.toFinset.filter (fun x : ℝ => 0 < x), p.rootMultiplicity x := by
  classical
  by_cases hp : p = 0
  · subst hp; simp
  · rw [← Multiset.toFinset_sum_count_eq (p.roots.filter (fun x : ℝ => 0 < x))]
    have htf : (p.roots.filter (fun x : ℝ => 0 < x)).toFinset =
        p.roots.toFinset.filter (fun x : ℝ => 0 < x) := by
      ext x; simp
    rw [htf]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Multiset.mem_toFinset] at hx
    rw [Multiset.count_filter_of_pos hx.2, Polynomial.count_roots p]

private lemma natDegree_derivative_real {p : Polynomial ℝ} (hp : 1 ≤ p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 := by
  have hne : p ≠ 0 := fun h => by subst h; simp at hp
  have hle : p.derivative.natDegree ≤ p.natDegree - 1 := Polynomial.natDegree_derivative_le p
  have hge : p.natDegree - 1 ≤ p.derivative.natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hp]
    have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    have hnat : ((p.natDegree - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    exact mul_ne_zero hlc hnat
  omega

private lemma derivative_ne_zero_of_natDegree_pos {p : Polynomial ℝ} (hp : 1 ≤ p.natDegree) :
    p.derivative ≠ 0 := by
  intro h0
  have hne : p ≠ 0 := fun h => by subst h; simp at hp
  have hc := congrArg (fun f : Polynomial ℝ => f.coeff (p.natDegree - 1)) h0
  rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hp] at hc
  have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hnat : ((p.natDegree - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  exact mul_ne_zero hlc hnat hc

private lemma rolle_count_on_finset {p : Polynomial ℝ} (hp : 1 ≤ p.natDegree)
    (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ p.roots) (_hS_nonempty : S.Nonempty) :
    ∃ C : Finset ℝ,
      Disjoint S C ∧
      C.card = S.card - 1 ∧
      (∀ c ∈ C, c ∈ p.derivative.roots) ∧
      (∀ c ∈ C, ∃ a ∈ S, ∃ b ∈ S, a < c ∧ c < b) := by
  classical
  have hder_ne : p.derivative ≠ 0 := derivative_ne_zero_of_natDegree_pos hp
  have hp_ne : p ≠ 0 := fun h => by subst h; simp at hp
  let L : List ℝ := S.sort (· ≤ ·)
  have hL_len : L.length = S.card := Finset.length_sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort S (· ≤ ·)
    have hnd := S.sort_nodup (· ≤ ·)
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have h1 := List.pairwise_iff_getElem.mp hle a b ha hb hab
    refine lt_of_le_of_ne h1 fun heq => ?_
    have hne : a ≠ b := by omega
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hfin : (⟨a, ha⟩ : Fin L.length) = ⟨b, hb⟩ := hinj heq
    exact hne (congrArg Fin.val hfin)
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
  let cfun : Fin (S.card - 1) → ℝ := fun i =>
    have hi1 : i.val < L.length := by omega
    have hi2 : i.val + 1 < L.length := by omega
    have hlt : L[i.val] < L[i.val + 1] :=
      List.pairwise_iff_getElem.mp hL_sorted i.val (i.val + 1) hi1 hi2 (by omega)
    have ha : p.eval L[i.val] = 0 :=
      (Polynomial.mem_roots hp_ne).mp (hS _ ((hL_mem _).mp (List.getElem_mem hi1)))
    have hb : p.eval L[i.val + 1] = 0 :=
      (Polynomial.mem_roots hp_ne).mp (hS _ ((hL_mem _).mp (List.getElem_mem hi2)))
    Classical.choose (bls_rolle_between hlt ha hb)
  have hcfun_spec : ∀ i : Fin (S.card - 1),
      have hi1 : i.val < L.length := by omega
      have hi2 : i.val + 1 < L.length := by omega
      L[i.val] < cfun i ∧ cfun i < L[i.val + 1] ∧ p.derivative.eval (cfun i) = 0 := fun i => by
    have hi1 : i.val < L.length := by omega
    have hi2 : i.val + 1 < L.length := by omega
    have hlt : L[i.val] < L[i.val + 1] :=
      List.pairwise_iff_getElem.mp hL_sorted i.val (i.val + 1) hi1 hi2 (by omega)
    have ha : p.eval L[i.val] = 0 :=
      (Polynomial.mem_roots hp_ne).mp (hS _ ((hL_mem _).mp (List.getElem_mem hi1)))
    have hb : p.eval L[i.val + 1] = 0 :=
      (Polynomial.mem_roots hp_ne).mp (hS _ ((hL_mem _).mp (List.getElem_mem hi2)))
    exact Classical.choose_spec (bls_rolle_between hlt ha hb)
  have hcfun_mono : StrictMono cfun := by
    intro i j hij
    have hi2 : i.val + 1 < L.length := by omega
    have hj1 : j.val < L.length := by omega
    have h1 := (hcfun_spec i).2.1
    have h2 := (hcfun_spec j).1
    have hle : L[i.val + 1] ≤ L[j.val] := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hij) with heq | hlt'
      · exact le_of_eq (by congr 1)
      · exact le_of_lt (List.pairwise_iff_getElem.mp hL_sorted (i.val + 1) j.val hi2 hj1 hlt')
    linarith
  let C : Finset ℝ := Finset.univ.image cfun
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxS hxC
    rw [Finset.mem_image] at hxC
    obtain ⟨i, _, rfl⟩ := hxC
    obtain ⟨j, hj, hxL⟩ := List.mem_iff_getElem.mp ((hL_mem (cfun i)).mpr hxS)
    have hi1 : i.val < L.length := by omega
    have hi2 : i.val + 1 < L.length := by omega
    have h1 := (hcfun_spec i).1
    have h2 := (hcfun_spec i).2.1
    rw [← hxL] at h1 h2
    by_cases hji : j ≤ i.val
    · have hle : L[j] ≤ L[i.val] := by
        rcases Nat.eq_or_lt_of_le hji with rfl | hlt'
        · exact le_rfl
        · exact le_of_lt (List.pairwise_iff_getElem.mp hL_sorted j i.val hj hi1 hlt')
      linarith
    · have hge : L[i.val + 1] ≤ L[j] := by
        rcases Nat.eq_or_lt_of_le (by omega : i.val + 1 ≤ j) with rfl | hlt'
        · exact le_rfl
        · exact le_of_lt (List.pairwise_iff_getElem.mp hL_sorted (i.val + 1) j hi2 hj hlt')
      linarith
  · rw [Finset.card_image_of_injective _ hcfun_mono.injective, Finset.card_fin]
  · intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨i, _, rfl⟩ := hc
    exact (Polynomial.mem_roots hder_ne).mpr (hcfun_spec i).2.2
  · intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨i, _, rfl⟩ := hc
    have hi1 : i.val < L.length := by omega
    have hi2 : i.val + 1 < L.length := by omega
    exact ⟨L[i.val], (hL_mem _).mp (List.getElem_mem hi1),
      L[i.val + 1], (hL_mem _).mp (List.getElem_mem hi2),
      (hcfun_spec i).1, (hcfun_spec i).2.1⟩

private lemma bls_isRealRooted_derivative {p : Polynomial ℝ} (hp : IsRealRooted p) :
    IsRealRooted p.derivative := by
  classical
  unfold IsRealRooted at hp ⊢
  by_cases hd : p.natDegree ≤ 1
  · apply Polynomial.Splits.of_natDegree_eq_zero
    have hle := Polynomial.natDegree_derivative_le p
    omega
  · push Not at hd
    have hp_ne : p ≠ 0 := fun h => by subst h; simp at hd
    have hder_ne : p.derivative ≠ 0 := derivative_ne_zero_of_natDegree_pos (by omega)
    have hcard_p : p.roots.card = p.natDegree := Polynomial.splits_iff_card_roots.mp hp
    let S := p.roots.toFinset
    have hS_ne : S.Nonempty := by
      have hpos : 0 < p.roots.card := by omega
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
      exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
    obtain ⟨C, hdisj, hCcard, hCmem, _⟩ :=
      rolle_count_on_finset (by omega) S (fun x hx => Multiset.mem_toFinset.mp hx) hS_ne
    rw [Polynomial.splits_iff_card_roots]
    apply le_antisymm (Polynomial.card_roots' p.derivative)
    rw [natDegree_derivative_real (by omega), card_roots_eq_sum_rootMultiplicity]
    let S' := S.filter (fun x => x ∈ p.derivative.roots)
    have hsub : S' ∪ C ⊆ p.derivative.roots.toFinset := by
      intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with hx1 | hx2
      · exact Multiset.mem_toFinset.mpr (Finset.mem_filter.mp hx1).2
      · exact Multiset.mem_toFinset.mpr (hCmem x hx2)
    have hdisj' : Disjoint S' C := Disjoint.mono_left (Finset.filter_subset _ _) hdisj
    have hsum1 : ∑ x ∈ S, (p.rootMultiplicity x - 1) ≤ ∑ x ∈ S', p.derivative.rootMultiplicity x := by
      have hsplit : ∑ x ∈ S, (p.rootMultiplicity x - 1) =
          ∑ x ∈ S', (p.rootMultiplicity x - 1) +
          ∑ x ∈ S.filter (fun x => ¬ x ∈ p.derivative.roots), (p.rootMultiplicity x - 1) :=
        (Finset.sum_filter_add_sum_filter_not S (fun x => x ∈ p.derivative.roots) _).symm
      have hz : ∑ x ∈ S.filter (fun x => ¬ x ∈ p.derivative.roots), (p.rootMultiplicity x - 1) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hnot := (Finset.mem_filter.mp hx).2
        have hm := rootMultiplicity_derivative_ge hp_ne x
        have h0 : p.derivative.rootMultiplicity x = 0 := by
          by_contra hne
          apply hnot
          exact (Polynomial.mem_roots hder_ne).mpr
            ((Polynomial.rootMultiplicity_pos hder_ne).mp (Nat.pos_of_ne_zero hne))
        omega
      rw [hsplit, hz, add_zero]
      exact Finset.sum_le_sum fun x _ => rootMultiplicity_derivative_ge hp_ne x
    have hsum2 : C.card ≤ ∑ x ∈ C, p.derivative.rootMultiplicity x := by
      calc C.card = ∑ _x ∈ C, 1 := by simp
        _ ≤ ∑ x ∈ C, p.derivative.rootMultiplicity x := Finset.sum_le_sum fun x hx =>
            (Polynomial.rootMultiplicity_pos hder_ne).mpr ((Polynomial.mem_roots hder_ne).mp (hCmem x hx))
    have hsum_S : ∑ x ∈ S, (p.rootMultiplicity x - 1) + S.card = p.natDegree := by
      have h1 : ∑ x ∈ S, (p.rootMultiplicity x - 1) + ∑ _x ∈ S, 1 = ∑ x ∈ S, p.rootMultiplicity x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hpos : 1 ≤ p.rootMultiplicity x :=
          (Polynomial.rootMultiplicity_pos hp_ne).mpr
            ((Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp hx))
        omega
      rw [Finset.sum_const, smul_eq_mul, mul_one, ← card_roots_eq_sum_rootMultiplicity, hcard_p] at h1
      exact h1
    have htot := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => p.derivative.rootMultiplicity x)
      hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_union hdisj'] at htot
    have hSpos : 1 ≤ S.card := Finset.Nonempty.card_pos hS_ne
    omega

private lemma bls_isRealRooted_iterate_derivative {p : Polynomial ℝ} (hp : IsRealRooted p) (k : ℕ) :
    IsRealRooted (Polynomial.derivative^[k] p) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact bls_isRealRooted_derivative ih

private lemma bls_derivative_nodup_pos {p : Polynomial ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hdeg : p.natDegree = M) (hR : IsRealRooted p) (hnd : p.roots.Nodup)
    (hpos : ∀ r ∈ p.roots, 0 < r) :
    p.derivative.natDegree = M - 1 ∧
    IsRealRooted p.derivative ∧
    p.derivative.roots.Nodup ∧
    (∀ r ∈ p.derivative.roots, 0 < r) := by
  classical
  have hp_ne : p ≠ 0 := fun h => by subst h; simp at hdeg; omega
  have hder_ne : p.derivative ≠ 0 := derivative_ne_zero_of_natDegree_pos (by omega)
  have hder_deg : p.derivative.natDegree = M - 1 := by
    rw [natDegree_derivative_real (by omega), hdeg]
  have hcard : p.roots.card = M := (Polynomial.splits_iff_card_roots.mp hR).trans hdeg
  let S := p.roots.toFinset
  have hScard : S.card = M := by
    rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨C, _, hCcard, hCmem, hCbet⟩ :=
    rolle_count_on_finset (by omega) S (fun x hx => Multiset.mem_toFinset.mp hx) hS_ne
  have hsub : C.val ≤ p.derivative.roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ C
    · rw [Multiset.count_eq_one_of_mem C.nodup hx]
      exact Multiset.one_le_count_iff_mem.mpr (hCmem x hx)
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  have hcard_eq : C.val.card = p.derivative.roots.card := by
    have hle1 : C.val.card ≤ p.derivative.roots.card := Multiset.card_le_card hsub
    have hle2 : p.derivative.roots.card ≤ M - 1 := hder_deg ▸ Polynomial.card_roots' p.derivative
    have hC1 : C.val.card = M - 1 := by simp [hCcard, hScard]
    omega
  have hroots_eq : p.derivative.roots = C.val := (Multiset.eq_of_le_of_card_le hsub (le_of_eq hcard_eq.symm)).symm
  refine ⟨hder_deg, ?_, ?_, ?_⟩
  · rw [IsRealRooted, Polynomial.splits_iff_card_roots, hroots_eq, hder_deg]
    simp [hCcard, hScard]
  · rw [hroots_eq]; exact C.nodup
  · intro r hr
    rw [hroots_eq] at hr
    obtain ⟨a, haS, _, _, har, _⟩ := hCbet r hr
    have ha_pos : 0 < a := hpos a (Multiset.mem_toFinset.mp haS)
    linarith

/-! ### Section 2: Proofs of Lemma 2.1 and Lemma 2.2 -/

private lemma coeff_iterate_derivative (p : Polynomial ℝ) (k j : ℕ) :
    (Polynomial.derivative^[k] p).coeff j =
      p.coeff (j + k) * ((j + k).descFactorial k : ℝ) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih (j + 1)]
    have hadd : j + 1 + k = j + (k + 1) := by omega
    rw [hadd, mul_assoc]
    congr 1
    have hdesc : (j + (k + 1)).descFactorial (k + 1) =
        (j + (k + 1)).descFactorial k * (j + 1) := by
      rw [Nat.descFactorial_succ]
      have hsub : j + (k + 1) - k = j + 1 := by omega
      rw [hsub, mul_comm]
    rw [hdesc, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

private lemma natDegree_iterate_derivative_le (p : Polynomial ℝ) (k : ℕ) :
    (Polynomial.derivative^[k] p).natDegree ≤ p.natDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 := Polynomial.natDegree_derivative_le (Polynomial.derivative^[k] p)
    omega

/-- Lemma 2.1: Rolle collapse from `n` to `d`. -/
theorem proof_lem_2_1_rolle
    {n d : ℕ} (hd : 1 ≤ d) (hnd : d ≤ n)
    (g : Polynomial ℝ) (hg : g ∈ polyZeroSum d) (hg0 : g.coeff d = 1)
    (h : Polynomial ℝ) (hh : h ∈ polyZeroSum n) (hhR : IsRealRooted h) :
    let htilde :=
      Polynomial.C ((Nat.factorial d : ℝ) / (Nat.factorial n : ℝ)) *
        (Polynomial.derivative^[n - d] h)
    htilde ∈ polyZeroSum d ∧ IsRealRooted htilde ∧ TgOp n d g h = TgOp d d g htilde := by
  have _ := hg; have _ := hg0
  intro htilde
  obtain ⟨hh_deg, hh_zero⟩ := bls_mem_polyZeroSum_iff.mp hh
  refine ⟨?_, ?_, ?_⟩
  · rw [bls_mem_polyZeroSum_iff]
    constructor
    · calc htilde.natDegree
          ≤ (Polynomial.derivative^[n - d] h).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ h.natDegree - (n - d) := natDegree_iterate_derivative_le h (n - d)
        _ ≤ d := by omega
    · simp only [htilde, Polynomial.coeff_C_mul, coeff_iterate_derivative]
      have hidx : d - 1 + (n - d) = n - 1 := by omega
      rw [hidx, hh_zero, zero_mul, mul_zero]
  · exact Polynomial.Splits.C_mul (bls_isRealRooted_iterate_derivative hhR (n - d)) _
  · unfold TgOp
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    split_ifs with hk1
    · rfl
    · congr 2
      have hnorm : normCoeff n h k = normCoeff d htilde k := by
        unfold normCoeff
        simp only [htilde, Polynomial.coeff_C_mul, coeff_iterate_derivative]
        have hidx : d - k + (n - d) = n - k := by omega
        rw [hidx]
        have h1 : (Nat.choose d k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (d - k) : ℝ) =
            (Nat.factorial d : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkd
        have h2 : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) =
            (Nat.factorial n : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (hkd.trans hnd)
        have h3 : ((n - k).descFactorial (n - d) : ℝ) * (Nat.factorial (d - k) : ℝ) =
            (Nat.factorial (n - k) : ℝ) := by
          have heq : d - k = (n - k) - (n - d) := by omega
          rw [heq, mul_comm]
          exact_mod_cast Nat.factorial_mul_descFactorial (by omega : n - d ≤ n - k)
        have hcd : (Nat.choose d k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
        have hcn : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (hkd.trans hnd)).ne'
        have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hfdk : (Nat.factorial (d - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - k))
        field_simp [hcd, hcn, hfn]
        have hkey : (Nat.choose n k : ℝ) * (Nat.factorial d : ℝ) * ((n - k).descFactorial (n - d) : ℝ) =
            (Nat.choose d k : ℝ) * (Nat.factorial n : ℝ) := by
          apply mul_right_cancel₀ (mul_ne_zero hfk hfdk)
          calc (Nat.choose n k : ℝ) * (Nat.factorial d : ℝ) * ((n - k).descFactorial (n - d) : ℝ) *
                ((Nat.factorial k : ℝ) * (Nat.factorial (d - k) : ℝ))
              = (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) *
                  (((n - k).descFactorial (n - d) : ℝ) * (Nat.factorial (d - k) : ℝ)) *
                  (Nat.factorial d : ℝ) := by ring
            _ = (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) *
                  (Nat.factorial d : ℝ) := by rw [h3]
            _ = (Nat.factorial n : ℝ) * (Nat.factorial d : ℝ) := by rw [h2]
            _ = (Nat.factorial n : ℝ) * ((Nat.choose d k : ℝ) * (Nat.factorial k : ℝ) *
                  (Nat.factorial (d - k) : ℝ)) := by rw [h1]
            _ = (Nat.choose d k : ℝ) * (Nat.factorial n : ℝ) *
                  ((Nat.factorial k : ℝ) * (Nat.factorial (d - k) : ℝ)) := by ring
        linear_combination h.coeff (n - k) * hkey.symm
      rw [hnorm]

private lemma bls_coeff_polarDeriv (m : ℕ) (f : Polynomial ℝ) (i : ℕ) :
    (polarDeriv m f).coeff i = ((m : ℝ) - (i : ℝ)) * f.coeff i := by
  simp only [polarDeriv, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  cases i with
  | zero => simp
  | succ i =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

private lemma choose_shift2_real {d j : ℕ} (hd : 2 ≤ d) (hj : j ≤ d - 2) :
    ((j + 2 : ℝ) * (j + 1 : ℝ)) * (Nat.choose d (j + 2) : ℝ) =
      ((d : ℝ) * ((d : ℝ) - 1)) * (Nat.choose (d - 2) j : ℝ) := by
  have hnat : (j + 2) * (j + 1) * Nat.choose d (j + 2) = d * (d - 1) * Nat.choose (d - 2) j := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : j + 2 ≤ d)
    have h2 := Nat.choose_mul_factorial_mul_factorial hj
    have hsub : d - (j + 2) = d - 2 - j := by omega
    rw [hsub] at h1
    have hfd : Nat.factorial d = d * (d - 1) * Nat.factorial (d - 2) := by
      have hd1 : d = (d - 1) + 1 := by omega
      have hd2 : d - 1 = (d - 2) + 1 := by omega
      have hstep1 : Nat.factorial d = d * Nat.factorial (d - 1) := by
        conv_lhs => rw [hd1]
        rw [Nat.factorial_succ, ← hd1]
      have hstep2 : Nat.factorial (d - 1) = (d - 1) * Nat.factorial (d - 2) := by
        conv_lhs => rw [hd2]
        rw [Nat.factorial_succ, ← hd2]
      rw [hstep1, hstep2, mul_assoc]
    have hfj : Nat.factorial (j + 2) = (j + 2) * (j + 1) * Nat.factorial j := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    have hpos : 0 < Nat.factorial j * Nat.factorial (d - 2 - j) :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (j + 2) * (j + 1) * Nat.choose d (j + 2) * (Nat.factorial j * Nat.factorial (d - 2 - j))
        = Nat.choose d (j + 2) * ((j + 2) * (j + 1) * Nat.factorial j) * Nat.factorial (d - 2 - j) := by ring
      _ = Nat.choose d (j + 2) * Nat.factorial (j + 2) * Nat.factorial (d - 2 - j) := by rw [hfj]
      _ = Nat.factorial d := h1
      _ = d * (d - 1) * Nat.factorial (d - 2) := hfd
      _ = d * (d - 1) * (Nat.choose (d - 2) j * Nat.factorial j * Nat.factorial (d - 2 - j)) := by rw [← h2]
      _ = d * (d - 1) * Nat.choose (d - 2) j * (Nat.factorial j * Nat.factorial (d - 2 - j)) := by ring
  have hcast : (((j + 2) * (j + 1) * Nat.choose d (j + 2) : ℕ) : ℝ) =
      ((d * (d - 1) * Nat.choose (d - 2) j : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at hcast
  exact hcast

private lemma coeff_TgOp (n d : ℕ) (g h : Polynomial ℝ) (r : ℕ) :
    (TgOp n d g h).coeff r =
      if r ≤ d ∧ d - r ≠ 1 then
        (Nat.choose d (d - r) : ℝ) * normCoeff d g (d - r) * normCoeff n h (d - r) /
          (1 - ((d - r : ℕ) : ℝ))
      else 0 := by
  unfold TgOp
  rw [Polynomial.finsetSum_coeff]
  by_cases hr : r ≤ d
  · rw [Finset.sum_eq_single (d - r)]
    · by_cases h1 : d - r = 1
      · simp [hr, h1]
      · simp [hr, h1, Nat.sub_sub_self hr]
    · intro k hk hne
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      split_ifs with hk1
      · simp
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
    · intro habs; exfalso; apply habs; exact Finset.mem_range.mpr (by omega)
  · rw [ite_eq_right (fun h => hr h.1)]
    apply Finset.sum_eq_zero; intro k hk
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    split_ifs with hk1
    · simp
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

private lemma coeff_szegoComp (m : ℕ) (f h : Polynomial ℝ) (r : ℕ) :
    (szegoComp m f h).coeff r =
      if r ≤ m then
        (Nat.choose m (m - r) : ℝ) * normCoeff m f (m - r) * normCoeff m h (m - r)
      else 0 := by
  unfold szegoComp
  rw [Polynomial.finsetSum_coeff]
  by_cases hr : r ≤ m
  · rw [ite_eq_left hr, Finset.sum_eq_single (m - r)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left (Nat.sub_sub_self hr).symm, mul_one]
    · intro k hk hne
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
    · intro habs; exfalso; apply habs; exact Finset.mem_range.mpr (by omega)
  · rw [ite_eq_right hr]
    apply Finset.sum_eq_zero; intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- Lemma 2.2: Degree-`(d - 2)` subspace identity, symmetry of `T_g`, and polar-derivative identity. -/
theorem proof_lem_2_2_subspace
    {d : ℕ} (hd : 2 ≤ d)
    (g h q : Polynomial ℝ)
    (hg : g ∈ polyZeroSum d) (hh : h ∈ polyZeroSum d) (hq : q ∈ polyLe (d - 2)) :
    TgOp d d g q =
      Polynomial.C (-(1 / ((d : ℝ) * ((d : ℝ) - 1)))) * szegoComp (d - 2) (polarDeriv d g) q ∧
    TgOp d d g h = TgOp d d h g ∧
    polarDeriv d (TgOp d d g h) =
      Polynomial.C (-(1 / ((d : ℝ) * ((d : ℝ) - 1)))) *
        szegoComp (d - 2) (polarDeriv d g) (polarDeriv d h) := by
  have _ := hg; have _ := hh
  have hq_deg : q.natDegree ≤ d - 2 := bls_mem_polyLe_iff.mp hq
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  refine ⟨?_, ?_, ?_⟩
  · ext r
    rw [coeff_TgOp, Polynomial.coeff_C_mul, coeff_szegoComp]
    by_cases hr : r ≤ d - 2
    · set j := d - 2 - r
      have hkj : d - r = j + 2 := by omega
      have h1 : r ≤ d ∧ d - r ≠ 1 := ⟨by omega, by omega⟩
      rw [ite_eq_left h1, ite_eq_left hr, hkj]
      unfold normCoeff
      have hsub1 : d - (j + 2) = r := by omega
      have hsub2 : d - 2 - j = r := by omega
      rw [hsub1, hsub2, bls_coeff_polarDeriv]
      have hsub3 : (d : ℝ) - (r : ℝ) = (j : ℝ) + 2 := by
        have : d = r + j + 2 := by omega
        have hcast : (d : ℝ) = (r : ℝ) + (j : ℝ) + 2 := by exact_mod_cast this
        linarith
      rw [hsub3]
      have hch := choose_shift2_real hd (by omega : j ≤ d - 2)
      have hc1 : (Nat.choose d (j + 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hc2 : (Nat.choose (d - 2) j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hj1 : 1 - ((j + 2 : ℕ) : ℝ) = -((j : ℝ) + 1) := by push_cast; ring
      have hj1ne : ((j : ℝ) + 1) ≠ 0 := by positivity
      rw [hj1]
      field_simp [hd0, hd1, hc1, hc2, hj1ne]
      linear_combination (g.coeff r * q.coeff r) * hch
    · rw [ite_eq_right hr, mul_zero]
      split_ifs with h1
      · have hq0 : q.coeff r = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        unfold normCoeff
        rw [Nat.sub_sub_self h1.1, hq0, zero_div, mul_zero, zero_div]
      · rfl
  · unfold TgOp
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk1
    · rfl
    · congr 2; ring
  · ext r
    rw [bls_coeff_polarDeriv, coeff_TgOp, Polynomial.coeff_C_mul, coeff_szegoComp]
    by_cases hr : r ≤ d - 2
    · set j := d - 2 - r
      have hkj : d - r = j + 2 := by omega
      have h1 : r ≤ d ∧ d - r ≠ 1 := ⟨by omega, by omega⟩
      rw [ite_eq_left h1, ite_eq_left hr, hkj]
      unfold normCoeff
      have hsub1 : d - (j + 2) = r := by omega
      have hsub2 : d - 2 - j = r := by omega
      rw [hsub1, hsub2, bls_coeff_polarDeriv, bls_coeff_polarDeriv]
      have hsub3 : (d : ℝ) - (r : ℝ) = (j : ℝ) + 2 := by
        have : d = r + j + 2 := by omega
        have hcast : (d : ℝ) = (r : ℝ) + (j : ℝ) + 2 := by exact_mod_cast this
        linarith
      rw [hsub3]
      have hch := choose_shift2_real hd (by omega : j ≤ d - 2)
      have hc1 : (Nat.choose d (j + 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hc2 : (Nat.choose (d - 2) j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hj1 : 1 - ((j + 2 : ℕ) : ℝ) = -((j : ℝ) + 1) := by push_cast; ring
      have hj1ne : ((j : ℝ) + 1) ≠ 0 := by positivity
      rw [hj1]
      field_simp [hd0, hd1, hc1, hc2, hj1ne]
      linear_combination (g.coeff r * h.coeff r) * hch
    · rw [ite_eq_right hr, mul_zero]
      split_ifs with h1
      · have hreq : r = d := by omega
        subst hreq; simp
      · simp

/-! ### Section 3: Descartes' Rule of Signs and Lemma 2.3 -/

/-- Number of strict sign changes in a list of nonzero real numbers. -/
private noncomputable def blsSignChangesList : List ℝ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a * b < 0 then 1 else 0) + blsSignChangesList (b :: t)

/-- Number of sign changes in the coefficient sequence of a real polynomial (ignoring zeros). -/
private noncomputable def blsPolySignChanges (p : Polynomial ℝ) : ℕ :=
  blsSignChangesList (((List.range (p.natDegree + 1)).map (fun k => p.coeff k)).filter (· ≠ 0))

private lemma blsSignChangesList_le_length_sub_one : ∀ l : List ℝ, blsSignChangesList l ≤ l.length - 1
  | [] => by simp [blsSignChangesList]
  | [_] => by simp [blsSignChangesList]
  | a :: b :: t => by
    have ih := blsSignChangesList_le_length_sub_one (b :: t)
    simp only [blsSignChangesList, List.length_cons] at ih ⊢
    split_ifs <;> omega

private lemma blsSignChangesList_cons_le (a : ℝ) (l : List ℝ) :
    blsSignChangesList l ≤ blsSignChangesList (a :: l) := by
  cases l with
  | nil => simp [blsSignChangesList]
  | cons b t => simp only [blsSignChangesList]; omega

private lemma blsSignChangesList_pos_scale : ∀ (l : List ℝ) (w : List ℝ),
    l.length = w.length → (∀ x ∈ w, 0 < x) →
    blsSignChangesList (List.zipWith (· * ·) l w) = blsSignChangesList l
  | [], [], _, _ => rfl
  | [_], [_], _, _ => rfl
  | a :: b :: t, u :: v :: s, hlen, hpos => by
    have hu : 0 < u := hpos u (by simp)
    have hv : 0 < v := hpos v (by simp)
    have hlen' : (b :: t).length = (v :: s).length := by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen ⊢
      exact hlen
    have ih := blsSignChangesList_pos_scale (b :: t) (v :: s) hlen'
      (fun x hx => hpos x (List.mem_cons_of_mem u hx))
    simp only [List.zipWith_cons_cons, blsSignChangesList] at ih ⊢
    rw [ih]
    have hiff : (a * u) * (b * v) < 0 ↔ a * b < 0 := by
      have hmul : (a * u) * (b * v) = (a * b) * (u * v) := by ring
      rw [hmul]
      exact mul_neg_iff.trans (by
        have huv : 0 < u * v := mul_pos hu hv
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · linarith
          · exact h1
        · intro hab; exact Or.inr ⟨hab, huv⟩)
    simp [hiff]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | [_], _ :: _ :: _, hlen, _ => by simp at hlen
  | _ :: _ :: _, [_], hlen, _ => by simp at hlen

private lemma polySignChanges_eq_of_ge (p : Polynomial ℝ) {N : ℕ} (hN : p.natDegree ≤ N) :
    blsPolySignChanges p =
      blsSignChangesList (((List.range (N + 1)).map (fun k => p.coeff k)).filter (· ≠ 0)) := by
  unfold blsPolySignChanges
  congr 1
  have hsplit : List.range (N + 1) = List.range (p.natDegree + 1) ++
      (List.range (N - p.natDegree)).map (fun i => p.natDegree + 1 + i) := by
    have : N + 1 = (p.natDegree + 1) + (N - p.natDegree) := by omega
    rw [this, List.range_add]
  rw [hsplit, List.map_append, List.filter_append]
  have hz : (((List.range (N - p.natDegree)).map (fun i => p.natDegree + 1 + i)).map
      (fun k => p.coeff k)).filter (· ≠ 0) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨_, ⟨i, _, rfl⟩, rfl⟩ := hx
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < p.natDegree + 1 + i)]
  rw [hz, List.append_nil]

private lemma filter_map_deriv_eq_zip (q : Polynomial ℝ) (hq : 1 ≤ q.natDegree) :
    let tail := (((List.range q.natDegree).map (fun k => q.coeff (k + 1))).filter (· ≠ 0))
    let derL := (((List.range (q.derivative.natDegree + 1)).map (fun k => q.derivative.coeff k)).filter (· ≠ 0))
    blsSignChangesList derL = blsSignChangesList tail := by
  intro tail derL
  have hdeg : q.derivative.natDegree + 1 = q.natDegree := by
    rw [natDegree_derivative_real hq]; omega
  let idx := (List.range q.natDegree).filter (fun k => decide (q.coeff (k + 1) ≠ 0))
  have htail : tail = idx.map (fun k => q.coeff (k + 1)) := by
    dsimp only [tail, idx]
    rw [List.filter_map]
    rfl
  have hderL : derL = idx.map (fun k => q.coeff (k + 1) * ((k : ℝ) + 1)) := by
    dsimp only [derL, idx]
    rw [hdeg, List.filter_map]
    have hfeq : (fun k : ℕ => decide (q.derivative.coeff k ≠ 0)) =
        (fun k : ℕ => decide (q.coeff (k + 1) ≠ 0)) := by
      funext k
      rw [Polynomial.coeff_derivative]
      have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hiff := mul_ne_zero_iff_right (a := q.coeff (k + 1)) hpos
      by_cases h : q.coeff (k + 1) ≠ 0 <;> simp [h, hiff]
    change (List.filter (fun k : ℕ => decide (q.derivative.coeff k ≠ 0)) (List.range q.natDegree)).map
        (fun k => q.derivative.coeff k) = _
    rw [hfeq]
    refine List.map_congr_left fun k _ => Polynomial.coeff_derivative q k
  have hzip : idx.map (fun k : ℕ => q.coeff (k + 1) * ((k : ℝ) + 1)) =
      List.zipWith (· * ·) (idx.map (fun k : ℕ => q.coeff (k + 1))) (idx.map (fun k : ℕ => (k : ℝ) + 1)) := by
    suffices ∀ l : List ℕ, l.map (fun k : ℕ => q.coeff (k + 1) * ((k : ℝ) + 1)) =
        List.zipWith (· * ·) (l.map (fun k : ℕ => q.coeff (k + 1))) (l.map (fun k : ℕ => (k : ℝ) + 1)) from
      this idx
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]
  rw [hderL, htail, hzip]
  have hw_pos : ∀ x ∈ idx.map (fun k : ℕ => (k : ℝ) + 1), (0 : ℝ) < x := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one
  exact blsSignChangesList_pos_scale _ _ (by simp) hw_pos

private lemma polySignChanges_X_mul (q : Polynomial ℝ) :
    blsPolySignChanges (Polynomial.X * q) = blsPolySignChanges q := by
  by_cases hq : q = 0
  · subst hq; simp [blsPolySignChanges]
  · have hdeg : (Polynomial.X * q).natDegree = q.natDegree + 1 := by
      rw [Polynomial.natDegree_X_mul hq]
    unfold blsPolySignChanges
    rw [hdeg, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Polynomial.coeff_X_mul_zero, List.filter_cons, ne_eq, not_true_eq_false,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    congr 1; congr 1
    refine List.map_congr_left fun k _ => ?_
    simp [Polynomial.coeff_X_mul]

private lemma exists_small_pos_shift {q : Polynomial ℝ} {k : ℕ} (hk : 1 ≤ k)
    (h0 : ∀ j, 1 ≤ j → j < k → q.coeff j = 0) (hck : q.coeff k ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ 0 < q.coeff k * (q.eval δ - q.eval 0) := by
  -- Write q(x) - q(0) = x^k * (q.coeff k + x * R(x))
  have hsum : ∀ x : ℝ, q.eval x - q.eval 0 =
      x ^ k * (q.coeff k + x * ∑ j ∈ Finset.range (q.natDegree + 1),
        if k + 1 ≤ j then q.coeff j * x ^ (j - (k + 1)) else 0) := by
    intro x
    rw [Polynomial.eval_eq_sum_range, ← Polynomial.coeff_zero_eq_eval_zero]
    have hsplit : (∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * x ^ j) - q.coeff 0 =
        ∑ j ∈ Finset.range (q.natDegree + 1), if 1 ≤ j then q.coeff j * x ^ j else 0 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
      symm
      rw [Finset.sum_range_succ']
      simp
    rw [hsplit]
    have hk_le : k ≤ q.natDegree := Polynomial.le_natDegree_of_ne_zero hck
    rw [mul_add, ← mul_assoc, Finset.mul_sum]
    have hsing : ∑ j ∈ Finset.range (q.natDegree + 1),
        (if 1 ≤ j then q.coeff j * x ^ j else 0) =
        q.coeff k * x ^ k + ∑ j ∈ Finset.range (q.natDegree + 1),
          if k + 1 ≤ j then q.coeff j * x ^ j else 0 := by
      have hdecomp : ∀ j ∈ Finset.range (q.natDegree + 1),
          (if 1 ≤ j then q.coeff j * x ^ j else 0) =
          (if j = k then q.coeff k * x ^ k else 0) +
          (if k + 1 ≤ j then q.coeff j * x ^ j else 0) := by
        intro j _
        by_cases hjk : j = k
        · subst hjk; simp [hk]
        · by_cases hgt : k + 1 ≤ j
          · simp [hjk, hgt, (by omega : 1 ≤ j)]
          · by_cases h1 : 1 ≤ j
            · have hlt : j < k := by omega
              simp [hjk, hgt, h1, h0 j h1 hlt]
            · simp [hjk, hgt, h1]
      rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]
    rw [hsing, mul_comm (x ^ k) (q.coeff k)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hgt
    · have hpow : x ^ k * x * x ^ (j - (k + 1)) = x ^ j := by
        rw [← pow_succ, ← pow_add, Nat.add_sub_cancel' hgt]
      linear_combination q.coeff j * hpow.symm
    · simp
  let B : ℝ := ∑ j ∈ Finset.range (q.natDegree + 1), |q.coeff j|
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let δ : ℝ := min (min (r / 2) 1) (|q.coeff k| / (2 * (B + 1)))
  have hδ_pos : 0 < δ := by
    apply lt_min (lt_min (by linarith) zero_lt_one)
    exact div_pos (abs_pos.mpr hck) (by linarith)
  have hδ_lt_r : δ < r := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hδ_le_1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_B : δ ≤ |q.coeff k| / (2 * (B + 1)) := min_le_right _ _
  refine ⟨δ, hδ_pos, hδ_lt_r, ?_⟩
  rw [hsum δ]
  set R : ℝ := ∑ j ∈ Finset.range (q.natDegree + 1),
    if k + 1 ≤ j then q.coeff j * δ ^ (j - (k + 1)) else 0
  have hR_bound : |R| ≤ B := by
    calc |R| ≤ ∑ j ∈ Finset.range (q.natDegree + 1),
          |if k + 1 ≤ j then q.coeff j * δ ^ (j - (k + 1)) else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (q.natDegree + 1), |q.coeff j| := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · rw [abs_mul, abs_pow, abs_of_pos hδ_pos]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hδ_pos.le hδ_le_1)
        · simp [abs_nonneg]
  have hδR : |δ * R| < |q.coeff k| := by
    rw [abs_mul, abs_of_pos hδ_pos]
    calc δ * |R| ≤ (|q.coeff k| / (2 * (B + 1))) * B :=
          mul_le_mul hδ_le_B hR_bound (abs_nonneg _) (div_nonneg (abs_nonneg _) (by linarith))
      _ < |q.coeff k| := by
        have hpos_ck : 0 < |q.coeff k| := abs_pos.mpr hck
        have hden : 0 < 2 * (B + 1) := by linarith
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith
  have hinner : 0 < q.coeff k * (q.coeff k + δ * R) := by
    have h1 : |q.coeff k * (δ * R)| < (q.coeff k) ^ 2 := by
      rw [← sq_abs (q.coeff k), abs_mul, sq]
      exact mul_lt_mul_of_pos_left hδR (abs_pos.mpr hck)
    have h2 := neg_lt_of_abs_lt h1
    nlinarith
  have hpow_pos : 0 < δ ^ k := pow_pos hδ_pos k
  have hfact : q.coeff k * (δ ^ k * (q.coeff k + δ * R)) =
      δ ^ k * (q.coeff k * (q.coeff k + δ * R)) := by ring
  rw [hfact]
  exact mul_pos hpow_pos hinner

/-- Descartes' Rule of Signs: the number of positive real roots (counted with multiplicity)
of a nonzero real polynomial is at most the number of sign changes in its coefficients. -/
private lemma bls_descartes_pos_roots {p : Polynomial ℝ} (hp : p ≠ 0) :
    (p.roots.filter (fun x : ℝ => 0 < x)).card ≤ blsPolySignChanges p := by
  classical
  -- Strong induction on p.natDegree
  suffices ∀ n : ℕ, ∀ p : Polynomial ℝ, p.natDegree ≤ n → p ≠ 0 →
      (p.roots.filter (fun x : ℝ => 0 < x)).card ≤ blsPolySignChanges p from
    this p.natDegree p le_rfl hp
  intro n
  induction n with
  | zero =>
    intro p hdeg hpne
    have hdeg0 : p.natDegree = 0 := by omega
    have h0 : p.roots = 0 := by
      have hle := Polynomial.card_roots' p
      rw [hdeg0] at hle
      exact Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    simp [h0]
  | succ n ih =>
    intro p hdeg hpne
    by_cases hdeg_le : p.natDegree ≤ n
    · exact ih p hdeg_le hpne
    · have hdeg_eq : p.natDegree = n + 1 := by omega
      by_cases h0 : p.coeff 0 = 0
      · -- Factor out X
        have hroot0 : p.IsRoot 0 := by rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero]; exact h0
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot0
        rw [map_zero, sub_zero] at hq
        have hqne : q ≠ 0 := fun h => hpne (by rw [hq, h, mul_zero])
        have hqdeg : q.natDegree ≤ n := by
          have := Polynomial.natDegree_X_mul hqne
          rw [← hq, hdeg_eq] at this; omega
        have hroots_eq : (p.roots.filter (fun x : ℝ => 0 < x)).card =
            (q.roots.filter (fun x : ℝ => 0 < x)).card := by
          rw [hq, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hqne),
              Polynomial.roots_X, Multiset.filter_add]
          simp
        rw [hroots_eq, hq, polySignChanges_X_mul]
        exact ih q hqdeg hqne
      · -- p.coeff 0 ≠ 0
        have hp_pos_deg : 1 ≤ p.natDegree := by omega
        have hder_ne : p.derivative ≠ 0 := derivative_ne_zero_of_natDegree_pos hp_pos_deg
        have hder_deg : p.derivative.natDegree ≤ n := by
          rw [natDegree_derivative_real hp_pos_deg, hdeg_eq]; omega
        have ih_der := ih p.derivative hder_deg hder_ne
        let S := p.roots.toFinset.filter (fun x : ℝ => 0 < x)
        by_cases hSempty : S = ∅
        · rw [card_roots_filter_pos_eq_sum]
          have : p.roots.toFinset.filter (fun x : ℝ => 0 < x) = ∅ := hSempty
          rw [this, Finset.sum_empty]; exact Nat.zero_le _
        · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
          obtain ⟨C, hdisj, hCcard, hCmem, hCbet⟩ :=
            rolle_count_on_finset hp_pos_deg S (fun x hx => Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1) hS_ne
          have hCpos : ∀ c ∈ C, 0 < c := by
            intro c hc
            obtain ⟨a, haS, _, _, hac, _⟩ := hCbet c hc
            have ha : 0 < a := (Finset.mem_filter.mp haS).2
            linarith
          -- Compare posRoots(p) and posRoots(p.derivative) via S and C
          let S' := S.filter (fun x => x ∈ p.derivative.roots)
          have hsub : S' ∪ C ⊆ p.derivative.roots.toFinset.filter (fun x : ℝ => 0 < x) := by
            intro x hx
            rw [Finset.mem_union] at hx
            rw [Finset.mem_filter, Multiset.mem_toFinset]
            rcases hx with hx1 | hx2
            · exact ⟨(Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2⟩
            · exact ⟨hCmem x hx2, hCpos x hx2⟩
          have hdisj' : Disjoint S' C := Disjoint.mono_left (Finset.filter_subset _ _) hdisj
          have hsum1 : ∑ x ∈ S, (p.rootMultiplicity x - 1) ≤ ∑ x ∈ S', p.derivative.rootMultiplicity x := by
            have hsplit : ∑ x ∈ S, (p.rootMultiplicity x - 1) =
                ∑ x ∈ S', (p.rootMultiplicity x - 1) +
                ∑ x ∈ S.filter (fun x => ¬ x ∈ p.derivative.roots), (p.rootMultiplicity x - 1) :=
              (Finset.sum_filter_add_sum_filter_not S (fun x => x ∈ p.derivative.roots) _).symm
            have hz : ∑ x ∈ S.filter (fun x => ¬ x ∈ p.derivative.roots), (p.rootMultiplicity x - 1) = 0 := by
              apply Finset.sum_eq_zero; intro x hx
              have hnot := (Finset.mem_filter.mp hx).2
              have hm := rootMultiplicity_derivative_ge hpne x
              have h0' : p.derivative.rootMultiplicity x = 0 := by
                by_contra hne
                apply hnot
                exact (Polynomial.mem_roots hder_ne).mpr
                  ((Polynomial.rootMultiplicity_pos hder_ne).mp (Nat.pos_of_ne_zero hne))
              omega
            rw [hsplit, hz, add_zero]
            exact Finset.sum_le_sum fun x _ => rootMultiplicity_derivative_ge hpne x
          have hsum2 : C.card ≤ ∑ x ∈ C, p.derivative.rootMultiplicity x := by
            calc C.card = ∑ _x ∈ C, 1 := by simp
              _ ≤ ∑ x ∈ C, p.derivative.rootMultiplicity x := Finset.sum_le_sum fun x hx =>
                  (Polynomial.rootMultiplicity_pos hder_ne).mpr ((Polynomial.mem_roots hder_ne).mp (hCmem x hx))
          have hsum_S : ∑ x ∈ S, (p.rootMultiplicity x - 1) + S.card =
              (p.roots.filter (fun x : ℝ => 0 < x)).card := by
            rw [card_roots_filter_pos_eq_sum]
            have h1 : ∑ x ∈ S, (p.rootMultiplicity x - 1) + ∑ _x ∈ S, 1 = ∑ x ∈ S, p.rootMultiplicity x := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x hx => ?_
              have hpos : 1 ≤ p.rootMultiplicity x :=
                (Polynomial.rootMultiplicity_pos hpne).mpr
                  ((Polynomial.mem_roots hpne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1))
              omega
            simpa [S] using h1
          have hSpos : 1 ≤ S.card := Finset.Nonempty.card_pos hS_ne
          -- Decompose blsPolySignChanges p into p.coeff 0 followed by tail
          let tail := (((List.range p.natDegree).map (fun k => p.coeff (k + 1))).filter (· ≠ 0))
          have hsc_p : blsPolySignChanges p = blsSignChangesList (p.coeff 0 :: tail) := by
            unfold blsPolySignChanges
            rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.filter_cons,
                ite_eq_left (by simpa using h0)]
            rfl
          have hsc_der : blsPolySignChanges p.derivative = blsSignChangesList tail := by
            unfold blsPolySignChanges
            exact filter_map_deriv_eq_zip p hp_pos_deg
          -- Find smallest k ≥ 1 with p.coeff k ≠ 0 (exists since p.natDegree = n + 1 ≥ 1)
          have hexk : ∃ k : ℕ, 1 ≤ k ∧ p.coeff k ≠ 0 :=
            ⟨p.natDegree, hp_pos_deg, Polynomial.leadingCoeff_ne_zero.mpr hpne⟩
          let k := Nat.find hexk
          have hk_spec := Nat.find_spec hexk
          have hk_min : ∀ j, 1 ≤ j → j < k → p.coeff j = 0 := by
            intro j hj1 hjk
            by_contra hne
            exact Nat.find_min hexk hjk ⟨hj1, hne⟩
          have hk_le : k ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero hk_spec.2
          have htail_head : ∃ rest : List ℝ, tail = p.coeff k :: rest := by
            have hrange : List.range p.natDegree =
                List.range (k - 1) ++ (k - 1) :: (List.range (p.natDegree - k)).map (fun i => k + i) := by
              have h1 : p.natDegree = (k - 1) + (p.natDegree - k + 1) := by omega
              conv_lhs => rw [h1]
              rw [List.range_add]
              congr 1
              rw [List.range_succ_eq_map, List.map_cons, List.map_map, add_zero]
              congr 1
              refine List.map_congr_left fun i _ => ?_
              dsimp; omega
            have hpref : (((List.range (k - 1)).map (fun j => p.coeff (j + 1))).filter (· ≠ 0)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx
              simp only [List.mem_map, List.mem_range] at hx
              obtain ⟨j, hj, rfl⟩ := hx
              simp [hk_min (j + 1) (by omega) (by omega)]
            refine ⟨(((List.range (p.natDegree - k)).map (fun i => k + i)).map (fun j => p.coeff (j + 1))).filter (· ≠ 0), ?_⟩
            dsimp only [tail]
            rw [hrange, List.map_append, List.map_cons, List.filter_append, hpref, List.nil_append,
                List.filter_cons, Nat.sub_add_cancel hk_spec.1]
            rw [ite_eq_left (by simpa using hk_spec.2)]
          obtain ⟨rest, htail_eq⟩ := htail_head
          by_cases hsign : p.coeff 0 * p.coeff k < 0
          · -- Opposite signs: blsPolySignChanges drops by 1!
            have hdrop : blsPolySignChanges p = blsPolySignChanges p.derivative + 1 := by
              rw [hsc_p, hsc_der, htail_eq, blsSignChangesList, ite_eq_left hsign]; omega
            have htot := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => p.derivative.rootMultiplicity x)
              hsub (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_union hdisj', ← card_roots_filter_pos_eq_sum] at htot
            omega
          · -- Same sign: extra root c₀ ∈ (0, r_min) of p.derivative!
            have hpos_prod : 0 < p.coeff 0 * p.coeff k :=
              lt_of_le_of_ne (not_lt.mp hsign) (Ne.symm (mul_ne_zero h0 hk_spec.2))
            let r_min := S.min' hS_ne
            have hr_min_mem : r_min ∈ S := Finset.min'_mem S hS_ne
            have hr_min_pos : 0 < r_min := (Finset.mem_filter.mp hr_min_mem).2
            have hr_min_root : p.eval r_min = 0 :=
              (Polynomial.mem_roots hpne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr_min_mem).1)
            obtain ⟨δ, hδ_pos, hδ_lt, hδ_shift⟩ :=
              exists_small_pos_shift hk_spec.1 hk_min hk_spec.2 hr_min_pos
            -- By IVT on [δ, r_min], find δ' ∈ [δ, r_min] with p.eval δ' = p.eval 0
            have hδ'_ex : ∃ δ' ∈ Set.Icc δ r_min, p.eval δ' = p.eval 0 := by
              have hval0 : p.eval 0 = p.coeff 0 := Polynomial.coeff_zero_eq_eval_zero p |>.symm
              by_cases hc0 : 0 < p.coeff 0
              · have hck : 0 < p.coeff k := by nlinarith
                have hgt : p.eval 0 < p.eval δ := by nlinarith
                have hmem : p.eval 0 ∈ Set.Icc (p.eval r_min) (p.eval δ) := by
                  rw [hr_min_root]; exact ⟨by linarith, hgt.le⟩
                exact intermediate_value_Icc' hδ_lt.le p.continuous.continuousOn hmem
              · have hc0' : p.coeff 0 < 0 := lt_of_le_of_ne (not_lt.mp hc0) h0
                have hck : p.coeff k < 0 := by nlinarith
                have hlt : p.eval δ < p.eval 0 := by nlinarith
                have hmem : p.eval 0 ∈ Set.Icc (p.eval δ) (p.eval r_min) := by
                  rw [hr_min_root]; exact ⟨hlt.le, by linarith⟩
                exact intermediate_value_Icc hδ_lt.le p.continuous.continuousOn hmem
            obtain ⟨δ', ⟨hδ'_ge, hδ'_le⟩, hδ'_eq⟩ := hδ'_ex
            have hδ'_pos : 0 < δ' := lt_of_lt_of_le hδ_pos hδ'_ge
            obtain ⟨c0, ⟨hc0_pos, hc0_lt_δ'⟩, hc0_deriv⟩ :=
              exists_deriv_eq_zero hδ'_pos p.continuous.continuousOn hδ'_eq.symm
            have hc0_root : p.derivative.eval c0 = 0 := by rwa [Polynomial.deriv] at hc0_deriv
            have hc0_lt_rmin : c0 < r_min := lt_of_lt_of_le hc0_lt_δ' hδ'_le
            have hc0_not_S' : c0 ∉ S' := by
              intro hmem
              have hmemS : c0 ∈ S := (Finset.mem_filter.mp hmem).1
              have hle : r_min ≤ c0 := Finset.min'_le S c0 hmemS
              linarith
            have hc0_not_C : c0 ∉ C := by
              intro hmem
              obtain ⟨a, haS, _, _, hac, _⟩ := hCbet c0 hmem
              have hle : r_min ≤ a := Finset.min'_le S a haS
              linarith
            have hc0_not_un : c0 ∉ S' ∪ C := by simp [hc0_not_S', hc0_not_C]
            have hc0_mem_der : c0 ∈ p.derivative.roots.toFinset.filter (fun x : ℝ => 0 < x) := by
              rw [Finset.mem_filter, Multiset.mem_toFinset]
              exact ⟨(Polynomial.mem_roots hder_ne).mpr hc0_root, hc0_pos⟩
            have hsub2 : insert c0 (S' ∪ C) ⊆ p.derivative.roots.toFinset.filter (fun x : ℝ => 0 < x) :=
              Finset.insert_subset_iff.mpr ⟨hc0_mem_der, hsub⟩
            have htot := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => p.derivative.rootMultiplicity x)
              hsub2 (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_insert hc0_not_un, Finset.sum_union hdisj', ← card_roots_filter_pos_eq_sum] at htot
            have hc0_mult : 1 ≤ p.derivative.rootMultiplicity c0 :=
              (Polynomial.rootMultiplicity_pos hder_ne).mpr hc0_root
            have hsc_le : blsPolySignChanges p.derivative ≤ blsPolySignChanges p := by
              rw [hsc_p, hsc_der]; exact blsSignChangesList_cons_le _ _
            omega

private lemma coeff_coeffRev (m : ℕ) (f : Polynomial ℝ) (k : ℕ) :
    (coeffRev m f).coeff k = if k ≤ m then f.coeff (m - k) else 0 := by
  unfold coeffRev
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ m
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hne; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne.symm, mul_zero]
    · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero; intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

private lemma bls_eval_coeffRev {m : ℕ} {f : Polynomial ℝ} (hf : f.natDegree ≤ m) {u : ℝ} (hu : u ≠ 0) :
    (coeffRev m f).eval u = u ^ m * f.eval u⁻¹ := by
  unfold coeffRev
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k => u ^ m * (f.coeff k * (u⁻¹) ^ k)) (m + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : m + 1 - 1 - k = m - k := by omega
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hsub]
  have hpow : u ^ m * (u⁻¹) ^ (m - k) = u ^ k := by
    have hm : u ^ m = u ^ k * u ^ (m - k) := by rw [← pow_add, Nat.add_sub_cancel' hkm]
    rw [hm, mul_assoc, ← mul_pow, mul_inv_cancel₀ hu, one_pow, mul_one]
  linear_combination f.coeff (m - k) * hpow.symm

private lemma deriv_coeffRev_eq {d : ℕ} (hd : 2 ≤ d) {g : Polynomial ℝ}
    (hg_deg : g.natDegree ≤ d) (hg1 : g.coeff (d - 1) = 0) :
    (coeffRev d g).derivative = Polynomial.X * coeffRev (d - 2) (polarDeriv d g) := by
  have _ := hg_deg
  ext k
  rw [Polynomial.coeff_derivative, coeff_coeffRev]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, ite_eq_left (by omega : 0 + 1 ≤ d)]
    simp [hg1]
  | succ k =>
    rw [Polynomial.coeff_X_mul, coeff_coeffRev, bls_coeff_polarDeriv]
    by_cases hk : k ≤ d - 2
    · have hk1 : k + 1 + 1 ≤ d := by omega
      rw [ite_eq_left hk1, ite_eq_left hk]
      have hsub1 : d - (k + 1 + 1) = d - 2 - k := by omega
      have hsub2 : (d : ℝ) - ((d - 2 - k : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by
        have : d = (d - 2 - k) + (k + 1) + 1 := by omega
        have hcast : (d : ℝ) = ((d - 2 - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      rw [hsub1, hsub2]; ring
    · rw [ite_eq_right (by omega), ite_eq_right hk, zero_mul]

private lemma prod_X_sub_coeffs {m : ℕ} (r : Fin m → ℝ) :
    let P : Polynomial ℝ := ∏ i : Fin m, (Polynomial.X - Polynomial.C (r i))
    P.Monic ∧ P.natDegree = m ∧
    (1 ≤ m → P.coeff (m - 1) = -(∑ i : Fin m, r i)) ∧
    (2 ≤ m → 2 * P.coeff (m - 2) = (∑ i : Fin m, r i) ^ 2 - ∑ i : Fin m, r i ^ 2) := by
  intro P
  induction m with
  | zero =>
    refine ⟨by simp [P], by simp [P], fun h => by omega, fun h => by omega⟩
  | succ m ih =>
    let r' : Fin m → ℝ := fun i => r i.castSucc
    obtain ⟨hmon', hdeg', hc1', hc2'⟩ := ih r'
    set P' : Polynomial ℝ := ∏ i : Fin m, (Polynomial.X - Polynomial.C (r' i))
    have hP : P = P' * (Polynomial.X - Polynomial.C (r (Fin.last m))) := by
      simp only [P, P', r', Fin.prod_univ_castSucc]
    have hmon : P.Monic := by
      rw [hP]; exact hmon'.mul (Polynomial.monic_X_sub_C _)
    have hdeg : P.natDegree = m + 1 := by
      rw [hP, Polynomial.natDegree_mul hmon'.ne_zero (Polynomial.X_sub_C_ne_zero _),
          hdeg', Polynomial.natDegree_X_sub_C]
    have hsum : ∑ i : Fin (m + 1), r i = (∑ i : Fin m, r' i) + r (Fin.last m) :=
      Fin.sum_univ_castSucc r
    have hsum_sq : ∑ i : Fin (m + 1), r i ^ 2 = (∑ i : Fin m, r' i ^ 2) + r (Fin.last m) ^ 2 :=
      Fin.sum_univ_castSucc (fun i => r i ^ 2)
    refine ⟨hmon, hdeg, ?_, ?_⟩
    · intro _
      rw [hP, mul_sub, Polynomial.coeff_sub, Nat.add_sub_cancel, hsum]
      cases m with
      | zero =>
        simp [P']
      | succ m' =>
        rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
        have hlc : P'.coeff (m' + 1) = 1 := by
          rw [← hdeg']; exact hmon'.leadingCoeff
        have hc1_m := hc1' (by omega)
        rw [Nat.add_sub_cancel] at hc1_m
        rw [hlc, hc1_m]
        ring
    · intro hm2
      rw [hP, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C, hsum, hsum_sq]
      cases m with
      | zero => omega
      | succ m' =>
        cases m' with
        | zero =>
          have hsub0 : 0 + 1 + 1 - 2 = 0 := rfl
          have hP'eq : P' = Polynomial.X - Polynomial.C (r' 0) := by
            dsimp only [P']; rw [Fin.prod_univ_one]
          rw [hsub0, Polynomial.coeff_mul_X_zero, Fin.sum_univ_one, Fin.sum_univ_one, hP'eq,
              Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero]
          ring
        | succ m'' =>
          have hsub1 : m'' + 1 + 1 + 1 - 2 = m'' + 1 := by omega
          have hsub2 : m'' + 1 + 1 - 1 = m'' + 1 := by omega
          have hsub3 : m'' + 1 + 1 - 2 = m'' := by omega
          rw [hsub1, Polynomial.coeff_mul_X]
          have h2 := hc2' (by omega)
          have h1 := hc1' (by omega)
          rw [hsub3] at h2
          rw [hsub2] at h1
          rw [h1]
          linarith

/-- Lemma 2.3: Strict interlacing of `D(g)` and strict sign alternation of `ã_k`. -/
theorem proof_lem_2_3_Dg_interlace
    {d : ℕ} (hd : 3 ≤ d)
    (r : Fin (d - 1) → ℝ) (hr_anti : StrictAnti r) (hr_pos : ∀ i, 0 < r i) :
    let g := (Polynomial.X + Polynomial.C (∑ i, r i)) * ∏ i, (Polynomial.X - Polynomial.C (r i))
    (polarDeriv d g).natDegree = d - 2 ∧
    (polarDeriv d g).coeff (d - 2) = (d : ℝ) * ((d : ℝ) - 1) * normCoeff d g 2 ∧
    (polarDeriv d g).coeff (d - 2) < 0 ∧
    (∃ ν : Fin (d - 2) → ℝ,
      StrictAnti ν ∧
      (∀ j, 0 < ν j) ∧
      (∀ j, (polarDeriv d g).eval (ν j) = 0) ∧
      (∀ (j : Fin (d - 2)) (i1 i2 : Fin (d - 1)),
        i1.val = j.val → i2.val = j.val + 1 → r i2 < ν j ∧ ν j < r i1)) ∧
    (∀ k, 2 ≤ k → k ≤ d → 0 < (-1 : ℝ) ^ (k - 1) * normCoeff d g k) := by
  intro g
  set S : ℝ := ∑ i : Fin (d - 1), r i
  set P : Polynomial ℝ := ∏ i : Fin (d - 1), (Polynomial.X - Polynomial.C (r i))
  obtain ⟨hPmon, hPdeg, hPc1, hPc2⟩ := prod_X_sub_coeffs r
  have hg_mon : g.Monic := (Polynomial.monic_X_add_C S).mul hPmon
  have hg_deg : g.natDegree = d := by
    have h1 : (Polynomial.X + Polynomial.C S).natDegree = 1 := Polynomial.natDegree_X_add_C S
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_add_C S).ne_zero hPmon.ne_zero, h1, hPdeg]
    omega
  have hg_c1 : g.coeff (d - 1) = 0 := by
    have hsub : d - 1 = (d - 2) + 1 := by omega
    rw [hsub]
    change ((Polynomial.X + Polynomial.C S) * P).coeff ((d - 2) + 1) = 0
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    have hlc : P.coeff ((d - 2) + 1) = 1 := by
      have : (d - 2) + 1 = d - 1 := by omega
      rw [this, ← hPdeg]; exact hPmon.leadingCoeff
    have hc1 := hPc1 (by omega)
    have hsub2 : d - 1 - 1 = d - 2 := by omega
    rw [hsub2] at hc1
    rw [hc1, hlc]; ring
  have hg_c2_neg : g.coeff (d - 2) < 0 := by
    have hsub : d - 2 = (d - 3) + 1 := by omega
    have hg_c2 : g.coeff (d - 2) = P.coeff (d - 3) + S * P.coeff (d - 2) := by
      conv_lhs => rw [hsub]
      change ((Polynomial.X + Polynomial.C S) * P).coeff ((d - 3) + 1) = _
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, ← hsub]
    have hc1 := hPc1 (by omega)
    have hc2 := hPc2 (by omega)
    have h1 : d - 1 - 1 = d - 2 := by omega
    have h2 : d - 1 - 2 = d - 3 := by omega
    rw [h1] at hc1
    rw [h2] at hc2
    have hsum_sq_pos : 0 < ∑ i : Fin (d - 1), r i ^ 2 := by
      have h0 : (⟨0, by omega⟩ : Fin (d - 1)) ∈ Finset.univ := Finset.mem_univ _
      have hle := Finset.single_le_sum (f := fun i : Fin (d - 1) => r i ^ 2)
        (fun i _ => sq_nonneg (r i)) h0
      have hpos0 : 0 < r ⟨0, by omega⟩ ^ 2 := pow_pos (hr_pos _) 2
      linarith
    have hS_sq : 0 ≤ S ^ 2 := sq_nonneg S
    have h2g : 2 * g.coeff (d - 2) = -(S ^ 2 + ∑ i : Fin (d - 1), r i ^ 2) := by
      have hS_def : ∑ i : Fin (d - 1), r i = S := rfl
      rw [hS_def] at hc1 hc2
      rw [hg_c2, hc1]; nlinarith [hc2]
    linarith
  have hD_c2 : (polarDeriv d g).coeff (d - 2) = (d : ℝ) * ((d : ℝ) - 1) * normCoeff d g 2 := by
    rw [bls_coeff_polarDeriv]
    unfold normCoeff
    have hch : (Nat.choose d 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
      have hnat : 2 * Nat.choose d 2 = d * (d - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
      have hcast : (2 : ℝ) * (Nat.choose d 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
        have : ((2 * Nat.choose d 2 : ℕ) : ℝ) = ((d * (d - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at this
        exact this
      linarith
    have hsub : (d : ℝ) - ((d - 2 : ℕ) : ℝ) = 2 := by
      have : (d : ℝ) = ((d - 2 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : d = (d - 2) + 2)
      linarith
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1 : (d : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [hsub, hch]
    field_simp [hd0, hd1]
  have hD_c2_neg : (polarDeriv d g).coeff (d - 2) < 0 := by
    rw [bls_coeff_polarDeriv]
    have hsub : (d : ℝ) - ((d - 2 : ℕ) : ℝ) = 2 := by
      have : (d : ℝ) = ((d - 2 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : d = (d - 2) + 2)
      linarith
    rw [hsub]; linarith
  have hD_deg : (polarDeriv d g).natDegree = d - 2 := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [bls_coeff_polarDeriv]
      by_cases hnd : n = d
      · subst hnd; simp
      · by_cases hnd1 : n = d - 1
        · subst hnd1; rw [hg_c1, mul_zero]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n), mul_zero]
    · exact Polynomial.le_natDegree_of_ne_zero (ne_of_lt hD_c2_neg)
  -- Construct ν via Rolle on g^# := coeffRev d g
  set gRev := coeffRev d g
  have hgRev_root : ∀ i : Fin (d - 1), gRev.eval (r i)⁻¹ = 0 := by
    intro i
    have hri : (r i)⁻¹ ≠ 0 := inv_ne_zero (hr_pos i).ne'
    rw [bls_eval_coeffRev (le_of_eq hg_deg) hri, inv_inv]
    simp only [g, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub]
    have hprod0 : ∏ j : Fin (d - 1), (r i - r j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [hprod0, mul_zero, mul_zero]
  have hder_rev : gRev.derivative = Polynomial.X * coeffRev (d - 2) (polarDeriv d g) :=
    deriv_coeffRev_eq (by omega) (le_of_eq hg_deg) hg_c1
  have hu_ex : ∀ j : Fin (d - 2),
      ∃ u : ℝ, (r ⟨j.val, by omega⟩)⁻¹ < u ∧ u < (r ⟨j.val + 1, by omega⟩)⁻¹ ∧
        gRev.derivative.eval u = 0 := by
    intro j
    have hlt : (r ⟨j.val, by omega⟩)⁻¹ < (r ⟨j.val + 1, by omega⟩)⁻¹ := by
      apply inv_strictAnti₀ (hr_pos _)
      exact hr_anti (show (⟨j.val, by omega⟩ : Fin (d - 1)) < ⟨j.val + 1, by omega⟩ from Nat.lt_succ_self _)
    exact bls_rolle_between hlt (hgRev_root _) (hgRev_root _)
  let u : Fin (d - 2) → ℝ := fun j => Classical.choose (hu_ex j)
  have hu_spec : ∀ j : Fin (d - 2),
      (r ⟨j.val, by omega⟩)⁻¹ < u j ∧ u j < (r ⟨j.val + 1, by omega⟩)⁻¹ ∧
        gRev.derivative.eval (u j) = 0 := fun j => Classical.choose_spec (hu_ex j)
  let ν : Fin (d - 2) → ℝ := fun j => (u j)⁻¹
  have hu_pos : ∀ j : Fin (d - 2), 0 < u j := fun j =>
    lt_trans (inv_pos.mpr (hr_pos _)) (hu_spec j).1
  have hν_pos : ∀ j : Fin (d - 2), 0 < ν j := fun j => inv_pos.mpr (hu_pos j)
  have hν_between : ∀ (j : Fin (d - 2)) (i1 i2 : Fin (d - 1)),
      i1.val = j.val → i2.val = j.val + 1 → r i2 < ν j ∧ ν j < r i1 := by
    intro j i1 i2 hi1 hi2
    have h1 : r i1 = r ⟨j.val, by omega⟩ := congrArg r (Fin.ext hi1)
    have h2 : r i2 = r ⟨j.val + 1, by omega⟩ := congrArg r (Fin.ext hi2)
    rw [h1, h2]
    have ⟨hlo, hhi, _⟩ := hu_spec j
    constructor
    · have := inv_strictAnti₀ (hu_pos j) hhi
      simpa [ν] using this
    · have := inv_strictAnti₀ (inv_pos.mpr (hr_pos _)) hlo
      simpa [ν] using this
  have hν_anti : StrictAnti ν := by
    intro j₁ j₂ hlt
    have h1 := (hν_between j₁ ⟨j₁.val, by omega⟩ ⟨j₁.val + 1, by omega⟩ rfl rfl).1
    have h2 := (hν_between j₂ ⟨j₂.val, by omega⟩ ⟨j₂.val + 1, by omega⟩ rfl rfl).2
    have hle : r ⟨j₂.val, by omega⟩ ≤ r ⟨j₁.val + 1, by omega⟩ := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
      · have hfin : (⟨j₂.val, by omega⟩ : Fin (d - 1)) = ⟨j₁.val + 1, by omega⟩ := Fin.ext heq.symm
        rw [hfin]
      · exact le_of_lt (hr_anti hlt')
    linarith
  have hν_root : ∀ j : Fin (d - 2), (polarDeriv d g).eval (ν j) = 0 := by
    intro j
    have h0 := (hu_spec j).2.2
    rw [hder_rev, Polynomial.eval_mul, Polynomial.eval_X,
        bls_eval_coeffRev (le_of_eq hD_deg) (hu_pos j).ne'] at h0
    have hne : u j * u j ^ (d - 2) ≠ 0 := mul_ne_zero (hu_pos j).ne' (pow_ne_zero _ (hu_pos j).ne')
    have h0' : (u j * u j ^ (d - 2)) * (polarDeriv d g).eval (ν j) = 0 := by
      dsimp only [ν]; linear_combination h0
    exact (mul_eq_zero.mp h0').resolve_left hne
  -- Strict sign alternation via Descartes on gRev
  have halt : ∀ k, 2 ≤ k → k ≤ d → 0 < (-1 : ℝ) ^ (k - 1) * normCoeff d g k := by
    have hgRev_c0 : gRev.coeff 0 = 1 := by
      rw [coeff_coeffRev, ite_eq_left (Nat.zero_le d), Nat.sub_zero, ← hg_deg]; exact hg_mon.leadingCoeff
    have hgRev_c1 : gRev.coeff 1 = 0 := by
      rw [coeff_coeffRev, ite_eq_left (by omega), hg_c1]
    have hgRev_ne : gRev ≠ 0 := fun h => by
      have := congrArg (fun p : Polynomial ℝ => p.coeff 0) h
      rw [hgRev_c0, Polynomial.coeff_zero] at this; norm_num at this
    have hgRev_deg : gRev.natDegree ≤ d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk; rw [coeff_coeffRev, ite_eq_right (by omega)]
    -- gRev has d - 1 distinct positive roots (r i)⁻¹
    let Rfin : Finset ℝ := Finset.univ.image (fun i : Fin (d - 1) => (r i)⁻¹)
    have hRfin_card : Rfin.card = d - 1 := by
      rw [Finset.card_image_of_injective]
      · exact Fintype.card_fin (d - 1)
      · intro i j heq
        exact hr_anti.injective (inv_injective heq)
    have hRfin_sub : Rfin.val ≤ gRev.roots.filter (fun x : ℝ => 0 < x) := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x ∈ Rfin
      · rw [Multiset.count_eq_one_of_mem Rfin.nodup hx]
        rw [Finset.mem_image] at hx
        obtain ⟨i, _, rfl⟩ := hx
        rw [Multiset.count_filter_of_pos (inv_pos.mpr (hr_pos i))]
        exact Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hgRev_ne).mpr (hgRev_root i))
      · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
    have hpos_ge : d - 1 ≤ (gRev.roots.filter (fun x : ℝ => 0 < x)).card := by
      have := Multiset.card_le_card hRfin_sub
      simpa [hRfin_card] using this
    have hdesc := bls_descartes_pos_roots hgRev_ne
    rw [polySignChanges_eq_of_ge gRev hgRev_deg] at hdesc
    -- Inspect the list L := ((range (d + 1)).map gRev.coeff).filter (≠ 0)
    let Lfull := (List.range (d + 1)).map (fun k => gRev.coeff k)
    let Lnz := Lfull.filter (· ≠ 0)
    have hLnz_eq : Lnz = 1 :: ((List.range (d - 1)).map (fun j => gRev.coeff (j + 2))).filter (· ≠ 0) := by
      have hr : List.range (d + 1) = 0 :: 1 :: (List.range (d - 1)).map (fun j => j + 2) := by
        have h1 : d + 1 = (d - 1) + 1 + 1 := by omega
        conv_lhs => rw [h1]
        rw [List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.map_map]
        rfl
      simp only [Lnz, Lfull, hr, List.map_cons, List.map_map, List.filter_cons, hgRev_c0, hgRev_c1]
      simp [Function.comp_def]
    have hLnz_len_le : Lnz.length ≤ d := by
      rw [hLnz_eq, List.length_cons]
      have := List.length_filter_le (fun x : ℝ => decide (x ≠ 0))
        ((List.range (d - 1)).map (fun j => gRev.coeff (j + 2)))
      simp only [List.length_map, List.length_range] at this
      omega
    have hsc_le : blsSignChangesList Lnz ≤ Lnz.length - 1 := blsSignChangesList_le_length_sub_one Lnz
    have hLnz_len : Lnz.length = d := by
      have h1 : d - 1 ≤ blsSignChangesList Lnz := hpos_ge.trans hdesc
      omega
    have hsc_eq : blsSignChangesList Lnz = d - 1 := by
      have h1 : d - 1 ≤ blsSignChangesList Lnz := hpos_ge.trans hdesc
      omega
    -- Hence NO element of ((range (d - 1)).map (fun j => gRev.coeff (j + 2))) was filtered out!
    let Ltail := (List.range (d - 1)).map (fun j => gRev.coeff (j + 2))
    have hfilt_len : (Ltail.filter (· ≠ 0)).length = Ltail.length := by
      rw [hLnz_eq, List.length_cons] at hLnz_len
      simp only [Ltail, List.length_map, List.length_range]
      omega
    have hall_nz : ∀ x ∈ Ltail, x ≠ 0 := by
      intro x hx
      by_contra hx0
      have hlt : (Ltail.filter (· ≠ 0)).length < Ltail.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨x, hx, by simp [hx0]⟩
      omega
    have hLnz_exact : Lnz = 1 :: Ltail := by
      rw [hLnz_eq]
      congr 1
      rw [List.filter_eq_self]
      intro x hx; simpa using hall_nz x hx
    -- Now prove by induction on l that blsSignChangesList l = l.length - 1 forces every adjacent product < 0
    have hadj_neg : ∀ (l : List ℝ), blsSignChangesList l = l.length - 1 →
        ∀ i : ℕ, (hi : i + 1 < l.length) → l[i] * l[i + 1] < 0 := by
      intro l
      induction l with
      | nil => intro _ i hi; simp at hi
      | cons a t ih =>
        cases t with
        | nil => intro _ i hi; simp at hi
        | cons b s =>
          intro hsc i hi
          have hle := blsSignChangesList_le_length_sub_one (b :: s)
          simp only [blsSignChangesList, List.length_cons] at hsc hle
          have hab : a * b < 0 := by
            by_contra hnot
            rw [ite_eq_right hnot] at hsc; omega
          have hsc_t : blsSignChangesList (b :: s) = (b :: s).length - 1 := by
            rw [ite_eq_left hab] at hsc; simp; omega
          cases i with
          | zero => exact hab
          | succ i => exact ih hsc_t i (by simp at hi ⊢; omega)
    have hLnz_alt : ∀ j : ℕ, (hj : j < Lnz.length) → 0 < (-1 : ℝ) ^ j * Lnz[j] := by
      intro j
      induction j with
      | zero =>
        intro hj
        simp [hLnz_exact]
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hneg := hadj_neg Lnz (by omega) j hj
        rw [pow_succ]
        have hmul : (-1 : ℝ) ^ j * (-1) * Lnz[j + 1] * ((-1 : ℝ) ^ j * Lnz[j]) =
            -(Lnz[j] * Lnz[j + 1]) := by
          have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          nlinarith
        nlinarith
    intro k hk2 hkd
    have hj : k - 1 < Lnz.length := by omega
    have hpos_k := hLnz_alt (k - 1) hj
    have hget : Lnz[k - 1] = gRev.coeff k := by
      have hkm : k - 1 = (k - 2) + 1 := by omega
      simp only [hLnz_exact, hkm, List.getElem_cons_succ, Ltail, List.getElem_map, List.getElem_range]
      have : k - 2 + 2 = k := by omega
      rw [this]
    rw [hget, coeff_coeffRev, ite_eq_left hkd] at hpos_k
    unfold normCoeff
    have hch_pos : 0 < (Nat.choose d k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkd)
    rw [← mul_div_assoc]
    exact div_pos hpos_k hch_pos
  exact ⟨hD_deg, hD_c2, hD_c2_neg, ⟨ν, hν_anti, hν_pos, hν_root, hν_between⟩, halt⟩

/-! ### Section 4: Grace's Theorem, Szegő's Composition Theorem, and Compactness Closedness -/

private noncomputable def apolarPair (m : ℕ) (P Q : Polynomial ℂ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1),
    (-1 : ℂ) ^ k * ((Nat.choose m k : ℂ)⁻¹) * P.coeff k * Q.coeff (m - k)

private lemma apolarPair_X_sub_C {m : ℕ} {P Q : Polynomial ℂ} (hQ : Q.natDegree ≤ m) (w : ℂ) :
    let DP : Polynomial ℂ :=
      Polynomial.C ((m + 1 : ℕ) : ℂ) * P + (Polynomial.C w - Polynomial.X) * P.derivative
    apolarPair (m + 1) P ((Polynomial.X - Polynomial.C w) * Q) =
      ((m + 1 : ℕ) : ℂ)⁻¹ * apolarPair m DP Q := by
  intro DP
  unfold apolarPair
  rw [Finset.mul_sum]
  have hQtop : Q.coeff (m + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hsplit :
      (∑ k ∈ Finset.range (m + 2),
        (-1 : ℂ) ^ k * ((Nat.choose (m + 1) k : ℂ)⁻¹) * P.coeff k *
          ((Polynomial.X - Polynomial.C w) * Q).coeff (m + 1 - k)) =
      (∑ j ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ j * ((Nat.choose (m + 1) j : ℂ)⁻¹) * P.coeff j * Q.coeff (m - j)) +
      (∑ j ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ j * ((Nat.choose (m + 1) (j + 1) : ℂ)⁻¹) * P.coeff (j + 1) * w * Q.coeff (m - j)) := by
    have h1 : ∀ k ∈ Finset.range (m + 2),
        (-1 : ℂ) ^ k * ((Nat.choose (m + 1) k : ℂ)⁻¹) * P.coeff k *
          ((Polynomial.X - Polynomial.C w) * Q).coeff (m + 1 - k) =
        (if k ≤ m then (-1 : ℂ) ^ k * ((Nat.choose (m + 1) k : ℂ)⁻¹) * P.coeff k * Q.coeff (m - k) else 0) +
        (if 1 ≤ k then -((-1 : ℂ) ^ k * ((Nat.choose (m + 1) k : ℂ)⁻¹) * P.coeff k * w * Q.coeff (m + 1 - k)) else 0) := by
      intro k hk
      have hk1 : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.sub_zero]
        rw [Polynomial.coeff_X_mul, hQtop, mul_zero, sub_zero,
            ite_eq_left (Nat.zero_le m), ite_eq_right (Nat.not_succ_le_zero 0), add_zero]
      · by_cases hkm : k ≤ m
        · have hsub : m + 1 - k = (m - k) + 1 := by omega
          rw [hsub, Polynomial.coeff_X_mul, ite_eq_left hkm, ite_eq_left (by omega : 1 ≤ k), ← hsub]
          ring
        · have hkeq : k = m + 1 := by omega
          subst hkeq
          rw [Nat.sub_self, Polynomial.coeff_X_mul_zero, zero_sub,
              ite_eq_right (Nat.not_succ_le_self m), ite_eq_left (by omega : 1 ≤ m + 1), zero_add]
          ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
      exact Finset.sum_congr rfl fun j hj => ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    · rw [Finset.sum_range_succ', ite_eq_right (by omega), add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ite_eq_left (by omega : 1 ≤ j + 1), Nat.succ_sub_succ, pow_succ]
      ring
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hDPj : DP.coeff j = ((m + 1 - j : ℕ) : ℂ) * P.coeff j + w * ((j + 1 : ℕ) : ℂ) * P.coeff (j + 1) := by
    simp only [DP, Polynomial.coeff_add, Polynomial.coeff_C_mul, sub_mul, Polynomial.coeff_sub]
    cases j with
    | zero =>
      simp only [Nat.sub_zero, Polynomial.coeff_X_mul_zero, Polynomial.coeff_derivative,
        Nat.cast_zero, zero_add, sub_zero, Nat.cast_one]
      ring
    | succ j =>
      simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      have hsub : ((m + 1 - (j + 1) : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) - ((j + 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hsub]
      push_cast
      ring
  rw [hDPj]
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : (Nat.choose m j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjm).ne'
  have hc1 : (Nat.choose (m + 1) j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc2 : (Nat.choose (m + 1) (j + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hid1 : ((m + 1 : ℕ) : ℂ) * (Nat.choose m j : ℂ) =
      ((m + 1 - j : ℕ) : ℂ) * (Nat.choose (m + 1) j : ℂ) := by
    have hnat : (m + 1) * Nat.choose m j = (m + 1 - j) * Nat.choose (m + 1) j := by
      have ha := Nat.choose_mul_factorial_mul_factorial hjm
      have hb := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ m + 1)
      have hfm : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
      have hfmj : Nat.factorial (m + 1 - j) = (m + 1 - j) * Nat.factorial (m - j) := by
        have : m + 1 - j = (m - j) + 1 := by omega
        rw [this, Nat.factorial_succ]
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (m - j)))
      calc (m + 1) * Nat.choose m j * (Nat.factorial j * Nat.factorial (m - j))
          = (m + 1) * (Nat.choose m j * Nat.factorial j * Nat.factorial (m - j)) := by ring
        _ = (m + 1) * Nat.factorial m := by rw [ha]
        _ = Nat.factorial (m + 1) := hfm.symm
        _ = Nat.choose (m + 1) j * Nat.factorial j * Nat.factorial (m + 1 - j) := hb.symm
        _ = Nat.choose (m + 1) j * Nat.factorial j * ((m + 1 - j) * Nat.factorial (m - j)) := by rw [hfmj]
        _ = (m + 1 - j) * Nat.choose (m + 1) j * (Nat.factorial j * Nat.factorial (m - j)) := by ring
    exact_mod_cast hnat
  have hid2 : ((m + 1 : ℕ) : ℂ) * (Nat.choose m j : ℂ) =
      ((j + 1 : ℕ) : ℂ) * (Nat.choose (m + 1) (j + 1) : ℂ) := by
    have hnat : (m + 1) * Nat.choose m j = (j + 1) * Nat.choose (m + 1) (j + 1) := by
      have ha := Nat.choose_mul_factorial_mul_factorial hjm
      have hb := Nat.choose_mul_factorial_mul_factorial (by omega : j + 1 ≤ m + 1)
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [hsub] at hb
      have hfm : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
      have hfj : Nat.factorial (j + 1) = (j + 1) * Nat.factorial j := Nat.factorial_succ j
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (m - j)))
      calc (m + 1) * Nat.choose m j * (Nat.factorial j * Nat.factorial (m - j))
          = (m + 1) * (Nat.choose m j * Nat.factorial j * Nat.factorial (m - j)) := by ring
        _ = (m + 1) * Nat.factorial m := by rw [ha]
        _ = Nat.factorial (m + 1) := hfm.symm
        _ = Nat.choose (m + 1) (j + 1) * Nat.factorial (j + 1) * Nat.factorial (m - j) := hb.symm
        _ = Nat.choose (m + 1) (j + 1) * ((j + 1) * Nat.factorial j) * Nat.factorial (m - j) := by rw [hfj]
        _ = (j + 1) * Nat.choose (m + 1) (j + 1) * (Nat.factorial j * Nat.factorial (m - j)) := by ring
    exact_mod_cast hnat
  have hinv1 : ((Nat.choose (m + 1) j : ℂ)⁻¹) =
      ((m + 1 : ℕ) : ℂ)⁻¹ * ((Nat.choose m j : ℂ)⁻¹) * ((m + 1 - j : ℕ) : ℂ) := by
    field_simp [hm1, hc0, hc1]; linear_combination hid1
  have hinv2 : ((Nat.choose (m + 1) (j + 1) : ℂ)⁻¹) =
      ((m + 1 : ℕ) : ℂ)⁻¹ * ((Nat.choose m j : ℂ)⁻¹) * ((j + 1 : ℕ) : ℂ) := by
    field_simp [hm1, hc0, hc2]; linear_combination hid2
  rw [hinv1, hinv2]; ring

private lemma polar_complex_halfPlane {m : ℕ} {P : Polynomial ℂ}
    (hPne : P ≠ 0) (hPdeg : P.natDegree ≤ m + 1)
    (hProots : ∀ r ∈ P.roots, r.im ≤ 0) {w : ℂ} (hw : 0 < w.im) :
    let DP : Polynomial ℂ :=
      Polynomial.C ((m + 1 : ℕ) : ℂ) * P + (Polynomial.C w - Polynomial.X) * P.derivative
    DP ≠ 0 ∧ DP.natDegree ≤ m ∧ ∀ z ∈ DP.roots, z.im ≤ 0 := by
  intro DP
  have hDP_deg : DP.natDegree ≤ m := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    simp only [DP, Polynomial.coeff_add, Polynomial.coeff_C_mul, sub_mul, Polynomial.coeff_sub]
    by_cases hkm : k = m + 1
    · subst hkm
      have h0 : P.coeff (m + 1 + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, h0, zero_mul, mul_zero,
        zero_sub, Nat.cast_add, Nat.cast_one]
      ring
    · have hkgt : m + 1 < k := by omega
      have h0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h1 : P.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      cases k with
      | zero => omega
      | succ k' =>
        simp only [h0, Polynomial.coeff_X_mul, Polynomial.coeff_derivative, h1, mul_zero, zero_mul,
          sub_zero, add_zero]
  have hP_eval_ne : ∀ z : ℂ, 0 < z.im → P.eval z ≠ 0 := by
    intro z hz h0
    have hmem : z ∈ P.roots := (Polynomial.mem_roots hPne).mpr h0
    have hle := hProots z hmem
    linarith
  have hDP_ne : DP ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval w) h0
    simp only [DP, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul, add_zero] at hev
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hP_eval_ne w hw ((mul_eq_zero.mp hev).resolve_left hm1)
  refine ⟨hDP_ne, hDP_deg, ?_⟩
  intro z₀ hz₀
  by_contra hpos
  push Not at hpos
  have hz₀_eval : DP.eval z₀ = 0 := (Polynomial.mem_roots hDP_ne).mp hz₀
  have hPz₀ : P.eval z₀ ≠ 0 := hP_eval_ne z₀ hpos
  have hz₀_ne_w : z₀ ≠ w := by
    intro heq; subst heq
    simp only [DP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul, add_zero] at hz₀_eval
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hPz₀ ((mul_eq_zero.mp hz₀_eval).resolve_left hm1)
  -- Express P'(z₀)/P(z₀) = ∑_{r ∈ P.roots} 1 / (z₀ - r)
  have hPsplit : P.Splits := IsAlgClosed.splits P
  have hlog : P.derivative.eval z₀ / P.eval z₀ = (P.roots.map fun r => (z₀ - r)⁻¹).sum := by
    have hfac := hPsplit.eq_prod_roots
    have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
    -- Prove for any multiset M of roots (none equal to z₀): deriv(∏ (X - C r))(z₀) / ∏ (z₀ - r) = ∑ (z₀ - r)⁻¹
    have hprod_log : ∀ M : Multiset ℂ, (∀ r ∈ M, z₀ - r ≠ 0) →
        let Q := (M.map fun r => Polynomial.X - Polynomial.C r).prod
        Q.derivative.eval z₀ / Q.eval z₀ = (M.map fun r => (z₀ - r)⁻¹).sum := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | cons a M ih =>
        intro hne
        have ha : z₀ - a ≠ 0 := hne a (Multiset.mem_cons_self a M)
        have hM : ∀ r ∈ M, z₀ - r ≠ 0 := fun r hr => hne r (Multiset.mem_cons_of_mem hr)
        set Q' := (M.map fun r => Polynomial.X - Polynomial.C r).prod
        have hQ'_ne : Q'.eval z₀ ≠ 0 := by
          simp only [Q', Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          apply Multiset.prod_ne_zero
          intro h0
          rw [Multiset.mem_map] at h0
          obtain ⟨r, hr, hreq⟩ := h0
          exact hM r hr hreq
        have hih := ih hM
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
          Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        change (Q'.eval z₀ + (z₀ - a) * Q'.derivative.eval z₀) / ((z₀ - a) * Q'.eval z₀) =
          (z₀ - a)⁻¹ + (M.map fun r => (z₀ - r)⁻¹).sum
        rw [← hih]
        field_simp [ha, hQ'_ne]
    have hne : ∀ r ∈ P.roots, z₀ - r ≠ 0 := fun r hr hsub =>
      hPz₀ (by rw [sub_eq_zero.mp hsub]; exact (Polynomial.mem_roots hPne).mp hr)
    have hQ := hprod_log P.roots hne
    set Q := (P.roots.map fun r => Polynomial.X - Polynomial.C r).prod
    have hQ_ne : Q.eval z₀ ≠ 0 := by
      intro h0
      apply hPz₀
      conv_lhs => rw [hfac]
      simp [Q, h0]
    conv_lhs => rw [hfac]
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_C, mul_div_mul_left _ _ hlc]
    exact hQ
  -- From DP(z₀) = 0, get (m + 1) / (z₀ - w) = P'(z₀) / P(z₀) = ∑_{r ∈ P.roots} (z₀ - r)⁻¹
  have havg : ((m + 1 : ℕ) : ℂ) * (z₀ - w)⁻¹ = (P.roots.map fun r => (z₀ - r)⁻¹).sum := by
    rw [← hlog]
    simp only [DP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X] at hz₀_eval
    have hzw : z₀ - w ≠ 0 := sub_ne_zero.mpr hz₀_ne_w
    field_simp [hzw, hPz₀]
    linear_combination hz₀_eval
  -- Now apply convexity of φ(u) := z₀.im * ‖u‖^2 + u.im!
  let k := P.roots.card
  have hk_le : k ≤ m + 1 := by
    have := Polynomial.card_roots' P; omega
  let u0 : ℂ := (z₀ - w)⁻¹
  -- Define Fin (m + 1) → ℂ vector of u_j (the k values (z₀ - r)⁻¹ padded with (m + 1 - k) zeros)
  let L : List ℂ := P.roots.toList.map fun r => (z₀ - r)⁻¹
  have hL_len : L.length = k := by simp [L, k]
  have hL_sum : L.sum = (P.roots.map fun r => (z₀ - r)⁻¹).sum := by
    simp [L]
  let u : Fin (m + 1) → ℂ := fun j => if hj : j.val < L.length then L[j.val] else 0
  have hu_sum : ∑ j : Fin (m + 1), u j = ((m + 1 : ℕ) : ℂ) * u0 := by
    rw [havg, ← hL_sum]
    have hsub : ∑ j : Fin (m + 1), u j = ∑ j : Fin L.length, L[j.val] := by
      have hsum_range : ∑ j : Fin (m + 1), u j = ∑ j ∈ Finset.range (m + 1),
          if hj : j < L.length then L[j] else 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => if hj : j < L.length then L[j] else 0)]
      rw [hsum_range]
      have hsplit : Finset.range (m + 1) = Finset.range L.length ∪
          (Finset.range (m + 1) \ Finset.range L.length) := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]; omega
      rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
      have hz : ∑ x ∈ Finset.range (m + 1) \ Finset.range L.length,
          (if hj : x < L.length then L[x] else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hx
        rw [dite_eq_right (not_lt.mpr hx.2)]
      rw [hz, add_zero]
      symm
      rw [Finset.sum_fin_eq_sum_range (fun j : Fin L.length => L[j.val])]
    rw [hsub]
    have hof : (∑ j : Fin L.length, L[j.val]) = (List.ofFn (fun j : Fin L.length => L[j.val])).sum :=
      (List.sum_ofFn).symm
    rw [hof, List.ofFn_getElem]
  have hphi_u : ∀ j : Fin (m + 1), z₀.im * ((u j).re ^ 2 + (u j).im ^ 2) + (u j).im ≤ 0 := by
    intro j
    dsimp only [u]
    split_ifs with hj
    · have hmem : L[j.val] ∈ L := List.getElem_mem hj
      rw [List.mem_map] at hmem
      obtain ⟨r, hr, hreq⟩ := hmem
      rw [← hreq]
      have hr_im : r.im ≤ 0 := hProots r (Multiset.mem_toList.mp hr)
      have hsub_ne : z₀ - r ≠ 0 := by
        intro h0; have := sub_eq_zero.mp h0; rw [this] at hpos; linarith
      have hnsq : 0 < Complex.normSq (z₀ - r) := Complex.normSq_pos.mpr hsub_ne
      have hcalc : z₀.im * (((z₀ - r)⁻¹).re ^ 2 + ((z₀ - r)⁻¹).im ^ 2) + ((z₀ - r)⁻¹).im =
          r.im / Complex.normSq (z₀ - r) := by
        simp only [Complex.inv_re, Complex.inv_im, Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
        have hnsq' : (z₀.re - r.re) * (z₀.re - r.re) + (z₀.im - r.im) * (z₀.im - r.im) ≠ 0 := by
          simpa [Complex.normSq_apply] using hnsq.ne'
        field_simp [hnsq']; ring
      rw [hcalc]
      exact div_nonpos_of_nonpos_of_nonneg hr_im hnsq.le
    · simp
  have hphi_u0_pos : 0 < z₀.im * (u0.re ^ 2 + u0.im ^ 2) + u0.im := by
    have hsub_ne : z₀ - w ≠ 0 := sub_ne_zero.mpr hz₀_ne_w
    have hnsq : 0 < Complex.normSq (z₀ - w) := Complex.normSq_pos.mpr hsub_ne
    have hcalc : z₀.im * (u0.re ^ 2 + u0.im ^ 2) + u0.im = w.im / Complex.normSq (z₀ - w) := by
      simp only [u0, Complex.inv_re, Complex.inv_im, Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
      have hnsq' : (z₀.re - w.re) * (z₀.re - w.re) + (z₀.im - w.im) * (z₀.im - w.im) ≠ 0 := by
        simpa [Complex.normSq_apply] using hnsq.ne'
      field_simp [hnsq']; ring
    rw [hcalc]
    exact div_pos hw hnsq
  -- Cauchy-Schwarz: (m + 1) * (u0.re^2 + u0.im^2) ≤ ∑ j, (u j).re^2 + (u j).im^2
  have hre_sum : ∑ j : Fin (m + 1), (u j).re = ((m + 1 : ℕ) : ℝ) * u0.re := by
    have h := congrArg Complex.re hu_sum
    simpa [Complex.re_sum] using h
  have him_sum : ∑ j : Fin (m + 1), (u j).im = ((m + 1 : ℕ) : ℝ) * u0.im := by
    have h := congrArg Complex.im hu_sum
    simpa [Complex.im_sum] using h
  have hcs_re : 0 ≤ ∑ j : Fin (m + 1), ((u j).re - u0.re) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcs_im : 0 ≤ ∑ j : Fin (m + 1), ((u j).im - u0.im) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsq_re : ((m + 1 : ℕ) : ℝ) * u0.re ^ 2 ≤ ∑ j : Fin (m + 1), (u j).re ^ 2 := by
    have hexp : ∑ j : Fin (m + 1), ((u j).re - u0.re) ^ 2 =
        (∑ j : Fin (m + 1), (u j).re ^ 2) - 2 * u0.re * (∑ j : Fin (m + 1), (u j).re) +
          ((m + 1 : ℕ) : ℝ) * u0.re ^ 2 := by
      have hpt : ∀ j : Fin (m + 1), ((u j).re - u0.re) ^ 2 =
          (u j).re ^ 2 + (-2 * u0.re * (u j).re) + u0.re ^ 2 := fun j => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hre_sum] at hexp
    linarith
  have hsq_im : ((m + 1 : ℕ) : ℝ) * u0.im ^ 2 ≤ ∑ j : Fin (m + 1), (u j).im ^ 2 := by
    have hexp : ∑ j : Fin (m + 1), ((u j).im - u0.im) ^ 2 =
        (∑ j : Fin (m + 1), (u j).im ^ 2) - 2 * u0.im * (∑ j : Fin (m + 1), (u j).im) +
          ((m + 1 : ℕ) : ℝ) * u0.im ^ 2 := by
      have hpt : ∀ j : Fin (m + 1), ((u j).im - u0.im) ^ 2 =
          (u j).im ^ 2 + (-2 * u0.im * (u j).im) + u0.im ^ 2 := fun j => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [him_sum] at hexp
    linarith
  have hsum_le : ∑ j : Fin (m + 1), (z₀.im * ((u j).re ^ 2 + (u j).im ^ 2) + (u j).im) ≤ 0 :=
    Finset.sum_nonpos fun j _ => hphi_u j
  have hsum_exp : ∑ j : Fin (m + 1), (z₀.im * ((u j).re ^ 2 + (u j).im ^ 2) + (u j).im) =
      z₀.im * ((∑ j : Fin (m + 1), (u j).re ^ 2) + (∑ j : Fin (m + 1), (u j).im ^ 2)) +
      (∑ j : Fin (m + 1), (u j).im) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_exp, him_sum] at hsum_le
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  nlinarith

private lemma grace_halfPlane : ∀ (m : ℕ) (P Q : Polynomial ℂ),
    P ≠ 0 → P.natDegree ≤ m → (∀ r ∈ P.roots, r.im ≤ 0) →
    Q ≠ 0 → Q.natDegree = m → (∀ w ∈ Q.roots, 0 < w.im) →
    apolarPair m P Q ≠ 0
  | 0, P, Q, hPne, hPdeg, _, hQne, hQdeg, _ => by
    unfold apolarPair
    rw [Finset.sum_range_one]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, inv_one, one_mul, Nat.sub_zero]
    have hP0 : P.coeff 0 ≠ 0 := by
      have : P.natDegree = 0 := Nat.eq_zero_of_le_zero hPdeg
      rw [← this]; exact Polynomial.leadingCoeff_ne_zero.mpr hPne
    have hQ0 : Q.coeff 0 ≠ 0 := by
      rw [← hQdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hQne
    exact mul_ne_zero hP0 hQ0
  | m + 1, P, Q, hPne, hPdeg, hProots, hQne, hQdeg, hQroots => by
    have hQsplit : Q.Splits := IsAlgClosed.splits Q
    have hQpos : 0 < Q.roots.card := by
      rw [Polynomial.splits_iff_card_roots.mp hQsplit, hQdeg]; omega
    obtain ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.mp hQpos
    have hw_im : 0 < w.im := hQroots w hw
    have hw_root : Q.IsRoot w := (Polynomial.mem_roots hQne).mp hw
    obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hw_root
    have hQ'ne : Q' ≠ 0 := fun h => hQne (by rw [hQ', h, mul_zero])
    have hQ'deg : Q'.natDegree = m := by
      have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero w) hQ'ne
      rw [← hQ', hQdeg, Polynomial.natDegree_X_sub_C] at this; omega
    have hQ'roots : ∀ z ∈ Q'.roots, 0 < z.im := by
      intro z hz
      apply hQroots z
      rw [hQ', Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero w) hQ'ne)]
      exact Multiset.mem_add.mpr (Or.inr hz)
    obtain ⟨hDPne, hDPdeg, hDProots⟩ := polar_complex_halfPlane hPne hPdeg hProots hw_im
    rw [hQ', apolarPair_X_sub_C (le_of_eq hQ'deg) w]
    have hm1 : (((m + 1 : ℕ) : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    exact mul_ne_zero hm1 (grace_halfPlane m _ Q' hDPne hDPdeg hDProots hQ'ne hQ'deg hQ'roots)

private lemma isRealRooted_of_complex_roots_real {p : Polynomial ℝ}
    (h : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, z.im = 0) :
    IsRealRooted p := by
  by_cases hp : p = 0
  · subst hp; exact Polynomial.Splits.zero
  · rw [IsRealRooted, Polynomial.splits_iff_card_roots]
    have hmap_ne : p.map (algebraMap ℝ ℂ) ≠ 0 :=
      Polynomial.map_ne_zero hp
    have hmap_deg : (p.map (algebraMap ℝ ℂ)).natDegree = p.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective p
    have hmap_card : (p.map (algebraMap ℝ ℂ)).roots.card = p.natDegree := by
      rw [← hmap_deg]
      exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
    -- Every root z of p.map has z = (z.re : ℂ), so map Complex.ofReal p.roots = (p.map ofReal).roots
    have hfac : p.map (algebraMap ℝ ℂ) =
        Polynomial.C (p.leadingCoeff : ℂ) *
          ((p.map (algebraMap ℝ ℂ)).roots.map fun z => Polynomial.X - Polynomial.C (z.re : ℂ)).prod := by
      have h1 := (IsAlgClosed.splits (p.map (algebraMap ℝ ℂ))).eq_prod_roots
      have hlc : (p.map (algebraMap ℝ ℂ)).leadingCoeff = (p.leadingCoeff : ℂ) := by
        rw [Polynomial.leadingCoeff, hmap_deg, Polynomial.coeff_map]; rfl
      rw [hlc] at h1
      conv_lhs => rw [h1]
      congr 1; congr 1
      refine Multiset.map_congr rfl fun z hz => ?_
      have him := h z hz
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
      rw [← hz_eq]
    let q : Polynomial ℝ := Polynomial.C p.leadingCoeff *
      (((p.map (algebraMap ℝ ℂ)).roots.map Complex.re).map fun r => Polynomial.X - Polynomial.C r).prod
    have hq_map : q.map (algebraMap ℝ ℂ) = p.map (algebraMap ℝ ℂ) := by
      rw [hfac]
      simp only [q, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
        Multiset.map_map, Function.comp_def, Polynomial.map_sub, Polynomial.map_X]
      rfl
    have hpq : p = q := Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective hq_map.symm
    have hq_splits : q.Splits := by
      apply Polynomial.Splits.C_mul
      apply Polynomial.Splits.multisetProd
      intro f hf
      rw [Multiset.mem_map] at hf
      obtain ⟨r, _, rfl⟩ := hf
      exact Polynomial.Splits.X_sub_C r
    rw [hpq]
    exact Polynomial.splits_iff_card_roots.mp hq_splits

private lemma bls_szegoComp_comm (m : ℕ) (f h : Polynomial ℝ) :
    szegoComp m f h = szegoComp m h f := by
  unfold szegoComp
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2; ring

private lemma bls_szegoComp_X_mul_right {m : ℕ} (A B : Polynomial ℝ) :
    szegoComp (m + 1) A (Polynomial.X * B) =
      Polynomial.X * szegoComp m (Polynomial.C (((m + 1 : ℕ) : ℝ)⁻¹) * A.derivative) B := by
  ext r
  rw [coeff_szegoComp]
  cases r with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, ite_eq_left (Nat.zero_le _), Nat.sub_zero]
    unfold normCoeff
    simp
  | succ r =>
    rw [Polynomial.coeff_X_mul, coeff_szegoComp]
    by_cases hr : r ≤ m
    · have hr1 : r + 1 ≤ m + 1 := by omega
      rw [ite_eq_left hr1, ite_eq_left hr]
      have hsub : m + 1 - (r + 1) = m - r := by omega
      have hsub' : m + 1 - (m - r) = r + 1 := by omega
      rw [hsub]
      unfold normCoeff
      rw [hsub', Nat.sub_sub_self hr, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
      have hch : ((r + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (m - r) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m (m - r) : ℝ) := by
        have hnat : (r + 1) * Nat.choose (m + 1) (m - r) = (m + 1) * Nat.choose m (m - r) := by
          have ha := Nat.choose_mul_factorial_mul_factorial (by omega : m - r ≤ m)
          have hb := Nat.choose_mul_factorial_mul_factorial (by omega : m - r ≤ m + 1)
          have hsub1 : m + 1 - (m - r) = r + 1 := by omega
          have hsub2 : m - (m - r) = r := by omega
          rw [hsub1] at hb; rw [hsub2] at ha
          have hfr : Nat.factorial (r + 1) = (r + 1) * Nat.factorial r := Nat.factorial_succ r
          have hfm : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
          apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos (m - r)) (Nat.factorial_pos r))
          calc (r + 1) * Nat.choose (m + 1) (m - r) * (Nat.factorial (m - r) * Nat.factorial r)
              = Nat.choose (m + 1) (m - r) * Nat.factorial (m - r) * ((r + 1) * Nat.factorial r) := by ring
            _ = Nat.choose (m + 1) (m - r) * Nat.factorial (m - r) * Nat.factorial (r + 1) := by rw [← hfr]
            _ = Nat.factorial (m + 1) := hb
            _ = (m + 1) * Nat.factorial m := hfm
            _ = (m + 1) * (Nat.choose m (m - r) * Nat.factorial (m - r) * Nat.factorial r) := by rw [← ha]
            _ = (m + 1) * Nat.choose m (m - r) * (Nat.factorial (m - r) * Nat.factorial r) := by ring
        exact_mod_cast hnat
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc1 : (Nat.choose (m + 1) (m - r) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hc2 : (Nat.choose m (m - r) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      field_simp [hm1, hc1, hc2]
      push_cast at hch ⊢
      linear_combination (A.coeff (r + 1) * B.coeff r) * hch.symm
    · rw [ite_eq_right (by omega), ite_eq_right hr]

private lemma szego_realRooted_neg_strict {m : ℕ} {A B : Polynomial ℝ}
    (hAdeg : A.natDegree = m) (hBdeg : B.natDegree ≤ m)
    (hAne : A ≠ 0) (hAR : IsRealRooted A) (hAneg : ∀ r ∈ A.roots, r < 0)
    (hBR : IsRealRooted B) :
    IsRealRooted (szegoComp m A B) := by
  by_cases hB0 : B = 0
  · subst hB0
    have h0 : szegoComp m A 0 = 0 := by ext r; simp [coeff_szegoComp, normCoeff]
    rw [h0]; exact Polynomial.Splits.zero
  · apply isRealRooted_of_complex_roots_real
    intro z₀ hz₀
    have hAB_ne : szegoComp m A B ≠ 0 := by
      intro h0; rw [h0, Polynomial.map_zero, Polynomial.roots_zero] at hz₀; exact Multiset.notMem_zero _ hz₀
    have hz₀_eval : ((szegoComp m A B).map (algebraMap ℝ ℂ)).eval z₀ = 0 :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero hAB_ne)).mp hz₀
    -- Show z₀.im > 0 is impossible (and z₀.im < 0 reduces by conjugation)
    have hnot_pos : ∀ z : ℂ, 0 < z.im → ((szegoComp m A B).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
      intro z hz hev
      -- Construct P := B.map (ofReal) and Q(w) := ∑ j, C(C(m, j) * (-1)^(m-j) * normCoeff m A j * z^(m-j)) * X^j
      let P : Polynomial ℂ := B.map (algebraMap ℝ ℂ)
      let Q : Polynomial ℂ :=
        ∑ j ∈ Finset.range (m + 1),
          Polynomial.C ((Nat.choose m j : ℂ) * (-1 : ℂ) ^ (m - j) *
            ((normCoeff m A j : ℝ) : ℂ) * z ^ (m - j)) * Polynomial.X ^ j
      have hPne : P ≠ 0 := Polynomial.map_ne_zero hB0
      have hPdeg : P.natDegree ≤ m := by
        rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]; exact hBdeg
      have hProots : ∀ r ∈ P.roots, r.im ≤ 0 := by
        intro r hr
        have hfac := hBR.eq_prod_roots
        have hPfac : P = Polynomial.C (B.leadingCoeff : ℂ) *
            (B.roots.map fun a : ℝ => Polynomial.X - Polynomial.C (a : ℂ)).prod := by
          dsimp only [P]
          conv_lhs => rw [hfac]
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
          congr 1; congr 1
          refine Multiset.map_congr rfl fun a _ => ?_
          simp only [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          rfl
        have hr_ev : P.eval r = 0 := (Polynomial.mem_roots hPne).mp hr
        rw [hPfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hr_ev
        have hlc : (B.leadingCoeff : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hB0)
        have hprod0 := (mul_eq_zero.mp hr_ev).resolve_left hlc
        rw [Multiset.prod_eq_zero_iff] at hprod0
        rw [Multiset.mem_map] at hprod0
        obtain ⟨f, hf, hf0⟩ := hprod0
        rw [Multiset.mem_map] at hf
        obtain ⟨a, _, rfl⟩ := hf
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hf0
        rw [hf0]; simp
      have hQcoeff : ∀ j : ℕ, Q.coeff j =
          if j ≤ m then (Nat.choose m j : ℂ) * (-1 : ℂ) ^ (m - j) *
            ((normCoeff m A j : ℝ) : ℂ) * z ^ (m - j) else 0 := by
        intro j
        dsimp only [Q]
        rw [Polynomial.finsetSum_coeff]
        by_cases hj : j ≤ m
        · rw [ite_eq_left hj, Finset.sum_eq_single j]
          · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
          · intro i _ hne; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne.symm, mul_zero]
          · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
        · rw [ite_eq_right hj]
          apply Finset.sum_eq_zero; intro i hi
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
      have hA0 : A.coeff 0 ≠ 0 := by
        intro h0
        have hroot0 : A.IsRoot 0 := by rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero]; exact h0
        have hlt := hAneg 0 ((Polynomial.mem_roots hAne).mpr hroot0)
        linarith
      have hQm : Q.coeff m ≠ 0 := by
        rw [hQcoeff, ite_eq_left le_rfl, Nat.sub_self, pow_zero, pow_zero, mul_one, mul_one,
            Nat.choose_self, Nat.cast_one, one_mul]
        unfold normCoeff
        rw [Nat.sub_self, Nat.choose_self, Nat.cast_one, div_one]
        exact Complex.ofReal_ne_zero.mpr hA0
      have hQdeg : Q.natDegree = m := by
        apply le_antisymm
        · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro j hj; rw [hQcoeff, ite_eq_right (by omega)]
        · exact Polynomial.le_natDegree_of_ne_zero hQm
      have hQne : Q ≠ 0 := fun h => hQm (by rw [h, Polynomial.coeff_zero])
      -- Evaluate Q(w) = w^m * A(-z / w) for w ≠ 0
      have hQeval : ∀ w : ℂ, w ≠ 0 →
          Q.eval w = w ^ m * (A.map (algebraMap ℝ ℂ)).eval (-z / w) := by
        intro w hw
        dsimp only [Q]
        rw [Polynomial.eval_finsetSum]
        have hAmap_deg : (A.map (algebraMap ℝ ℂ)).natDegree ≤ m := by
          rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]; exact le_of_eq hAdeg
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hAmap_deg), Finset.mul_sum]
        rw [← Finset.sum_range_reflect (fun k => w ^ m *
            ((A.map (algebraMap ℝ ℂ)).coeff k * (-z / w) ^ k)) (m + 1)]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : m + 1 - 1 - j = m - j := by omega
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          hsub, Polynomial.coeff_map]
        change (Nat.choose m j : ℂ) * (-1 : ℂ) ^ (m - j) * ((normCoeff m A j : ℝ) : ℂ) * z ^ (m - j) * w ^ j =
          w ^ m * ((A.coeff (m - j) : ℂ) * (-z / w) ^ (m - j))
        unfold normCoeff
        have hc : (Nat.choose m j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjm).ne'
        have hdiv : ((A.coeff (m - j) / (Nat.choose m j : ℝ) : ℝ) : ℂ) =
            (A.coeff (m - j) : ℂ) / (Nat.choose m j : ℂ) := by push_cast; rfl
        rw [hdiv, div_pow, neg_pow]
        have hwm : w ^ m = w ^ j * w ^ (m - j) := by rw [← pow_add, Nat.add_sub_cancel' hjm]
        rw [hwm]
        have hwpow : w ^ (m - j) ≠ 0 := pow_ne_zero _ hw
        field_simp [hc, hwpow]
        ring
      have hQroots : ∀ w ∈ Q.roots, 0 < w.im := by
        intro w hw
        have hw_ev : Q.eval w = 0 := (Polynomial.mem_roots hQne).mp hw
        by_cases hw0 : w = 0
        · subst hw0
          exfalso
          have hQ0 : Q.eval 0 = (-1 : ℂ) ^ m * (A.coeff m : ℂ) * z ^ m := by
            rw [← Polynomial.coeff_zero_eq_eval_zero, hQcoeff, ite_eq_left (Nat.zero_le m)]
            unfold normCoeff
            simp
          rw [hQ0] at hw_ev
          have hAm : (A.coeff m : ℂ) ≠ 0 := by
            rw [← hAdeg]; exact Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hAne)
          have hz_ne : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
          have hprod_ne : (-1 : ℂ) ^ m * (A.coeff m : ℂ) * z ^ m ≠ 0 :=
            mul_ne_zero (mul_ne_zero (pow_ne_zero m (by norm_num)) hAm) (pow_ne_zero m hz_ne)
          exact hprod_ne hw_ev
        · rw [hQeval w hw0] at hw_ev
          have hAev : (A.map (algebraMap ℝ ℂ)).eval (-z / w) = 0 :=
            (mul_eq_zero.mp hw_ev).resolve_left (pow_ne_zero m hw0)
          have hfac := hAR.eq_prod_roots
          have hAfac : A.map (algebraMap ℝ ℂ) = Polynomial.C (A.leadingCoeff : ℂ) *
              (A.roots.map fun a : ℝ => Polynomial.X - Polynomial.C (a : ℂ)).prod := by
            conv_lhs => rw [hfac]
            rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
            congr 1; congr 1
            refine Multiset.map_congr rfl fun a _ => ?_
            simp only [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
            rfl
          rw [hAfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hAev
          have hlc : (A.leadingCoeff : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hAne)
          have hprod0 := (mul_eq_zero.mp hAev).resolve_left hlc
          rw [Multiset.prod_eq_zero_iff] at hprod0
          rw [Multiset.mem_map] at hprod0
          obtain ⟨f, hf, hf0⟩ := hprod0
          rw [Multiset.mem_map] at hf
          obtain ⟨a, haA, rfl⟩ := hf
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hf0
          have ha_neg : a < 0 := hAneg a haA
          have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_neg.ne
          have hw_eq : w = z / ((-a : ℝ) : ℂ) := by
            have h1 : -z = (a : ℂ) * w := (div_eq_iff hw0).mp hf0
            rw [Complex.ofReal_neg]
            field_simp [ha_ne]
            linear_combination -h1
          rw [hw_eq, Complex.div_ofReal_im]
          exact div_pos hz (by linarith)
      have hap0 : apolarPair m P Q = 0 := by
        unfold apolarPair
        rw [← Finset.sum_range_reflect (fun k => (-1 : ℂ) ^ k * ((Nat.choose m k : ℂ)⁻¹) *
            P.coeff k * Q.coeff (m - k)) (m + 1)]
        have hsum_eq : (∑ j ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ (m + 1 - 1 - j) * ((Nat.choose m (m + 1 - 1 - j) : ℂ)⁻¹) *
              P.coeff (m + 1 - 1 - j) * Q.coeff (m - (m + 1 - 1 - j))) =
            ((szegoComp m A B).map (algebraMap ℝ ℂ)).eval z := by
          unfold szegoComp
          rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub1 : m + 1 - 1 - j = m - j := by omega
          have hsub2 : m - (m - j) = j := Nat.sub_sub_self hjm
          rw [hsub1, hsub2, hQcoeff j, ite_eq_left hjm, Nat.choose_symm hjm]
          simp only [P, Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          change (-1 : ℂ) ^ (m - j) * (Nat.choose m j : ℂ)⁻¹ * (B.coeff (m - j) : ℂ) *
              ((Nat.choose m j : ℂ) * (-1 : ℂ) ^ (m - j) * ((normCoeff m A j : ℝ) : ℂ) * z ^ (m - j)) =
            (((Nat.choose m j : ℝ) * normCoeff m A j * normCoeff m B j : ℝ) : ℂ) * z ^ (m - j)
          unfold normCoeff
          have hc : (Nat.choose m j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjm).ne'
          have hsq : (-1 : ℂ) ^ (m - j) * (-1 : ℂ) ^ (m - j) = 1 := by
            rw [← mul_pow]; norm_num
          push_cast
          field_simp [hc]
          linear_combination (B.coeff (m - j) : ℂ) * (A.coeff (m - j) : ℂ) * z ^ (m - j) * hsq
        rw [hsum_eq]
        exact hev
      exact grace_halfPlane m P Q hPne hPdeg hProots hQne hQdeg hQroots hap0
    by_contra him_ne
    rcases lt_or_gt_of_ne him_ne with hneg | hpos
    · have hconj_eval : ((szegoComp m A B).map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z₀) = 0 := by
        have h1 : Polynomial.eval (starRingEnd ℂ z₀) ((szegoComp m A B).map (algebraMap ℝ ℂ)) =
            starRingEnd ℂ (Polynomial.eval z₀ ((szegoComp m A B).map (algebraMap ℝ ℂ))) := by
          rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
          congr 1; ext x; simp
        rw [h1, hz₀_eval, map_zero]
      exact hnot_pos (starRingEnd ℂ z₀) (by simp [hneg]) hconj_eval
    · exact hnot_pos z₀ hpos hz₀_eval

/-- Compactness closedness of real-rootedness (Hurwitz limit for univariate real polynomials):
if a sequence of real-rooted polynomials of degree `≤ d` converges coefficient-wise to `P`,
then `P` is real-rooted. -/
private lemma bls_isRealRooted_of_tendsto {d : ℕ} {Pseq : ℕ → Polynomial ℝ} {P : Polynomial ℝ}
    (hdeg : ∀ n, (Pseq n).natDegree ≤ d)
    (hR : ∀ n, IsRealRooted (Pseq n))
    (htend : ∀ k, Filter.Tendsto (fun n => (Pseq n).coeff k) Filter.atTop (nhds (P.coeff k))) :
    IsRealRooted P := by
  by_cases hP0 : P = 0
  · subst hP0; exact Polynomial.Splits.zero
  · -- Represent each Pseq n as C (s n) * ∏ i : Fin d, (C (a n i) * X - C (b n i)) with a^2 + b^2 = 1
    have hrep : ∀ n : ℕ, ∃ (s : ℝ) (v : Fin d → ℝ × ℝ),
        (∀ i, (v i).1 ^ 2 + (v i).2 ^ 2 = 1) ∧
        Pseq n = Polynomial.C s * ∏ i : Fin d, (Polynomial.C (v i).1 * Polynomial.X - Polynomial.C (v i).2) := by
      intro n
      by_cases hn0 : Pseq n = 0
      · refine ⟨0, fun _ => (1, 0), fun _ => by norm_num, by simp [hn0]⟩
      · have hfac := (hR n).eq_prod_roots
        let L : List ℝ := (Pseq n).roots.toList
        have hLlen : L.length = (Pseq n).natDegree := by
          simp [L, Polynomial.splits_iff_card_roots.mp (hR n)]
        have hLle : L.length ≤ d := hLlen ▸ hdeg n
        let v : Fin d → ℝ × ℝ := fun i =>
          if hi : i.val < L.length then
            let r := L[i.val]
            let ρ := Real.sqrt (1 + r ^ 2)
            (ρ⁻¹, r * ρ⁻¹)
          else (0, -1)
        let s : ℝ := (Pseq n).leadingCoeff *
          ∏ i : Fin d, if hi : i.val < L.length then Real.sqrt (1 + L[i.val] ^ 2) else 1
        refine ⟨s, v, ?_, ?_⟩
        · intro i
          dsimp only [v]
          split_ifs with hi
          · set r := L[i.val]
            have hpos : 0 < 1 + r ^ 2 := by positivity
            have hsq : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt hpos.le
            have hne : Real.sqrt (1 + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
            field_simp [hne]
            linear_combination -hsq
          · norm_num
        · dsimp only [s, v]
          have hmul : Polynomial.C ((Pseq n).leadingCoeff *
                ∏ i : Fin d, if hi : i.val < L.length then Real.sqrt (1 + L[i.val] ^ 2) else 1) *
              ∏ i : Fin d, (Polynomial.C (if hi : i.val < L.length then (Real.sqrt (1 + L[i.val] ^ 2))⁻¹ else 0) * Polynomial.X -
                Polynomial.C (if hi : i.val < L.length then L[i.val] * (Real.sqrt (1 + L[i.val] ^ 2))⁻¹ else -1)) =
              Polynomial.C (Pseq n).leadingCoeff *
                ∏ i : Fin d, if hi : i.val < L.length then (Polynomial.X - Polynomial.C L[i.val]) else 1 := by
            rw [map_mul, mul_assoc, map_prod, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            split_ifs with hi
            · have hpos : 0 < 1 + L[i.val] ^ 2 := by positivity
              have hne : Real.sqrt (1 + L[i.val] ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
              rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul]
              congr 1; congr 1
              field_simp [hne]
            · simp
          trans (Polynomial.C (Pseq n).leadingCoeff *
              ∏ i : Fin d, if hi : i.val < L.length then (Polynomial.X - Polynomial.C L[i.val]) else 1)
          · exact hfac.trans (by
              congr 1
              have hprod_eq : (∏ i : Fin d, if hi : i.val < L.length then (Polynomial.X - Polynomial.C L[i.val]) else 1) =
                  ((Pseq n).roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
                have h1 : (∏ i : Fin d, if hi : i.val < L.length then (Polynomial.X - Polynomial.C L[i.val]) else 1) =
                    ∏ i : Fin L.length, (Polynomial.X - Polynomial.C L[i.val]) := by
                  rw [Fin.prod_univ_eq_prod_range (fun j => if hj : j < L.length then (Polynomial.X - Polynomial.C L[j]) else 1)]
                  have hsplit : Finset.range d = Finset.range L.length ∪ (Finset.range d \ Finset.range L.length) := by
                    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]; omega
                  rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
                  have h1' : (∏ x ∈ Finset.range d \ Finset.range L.length,
                      if hj : x < L.length then (Polynomial.X - Polynomial.C L[x]) else 1) = 1 :=
                    Finset.prod_eq_one fun x hx => by
                      simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hx
                      rw [dite_eq_right (not_lt.mpr hx.2)]
                  rw [h1', mul_one]
                  symm
                  rw [Finset.prod_fin_eq_prod_range (fun j : Fin L.length => Polynomial.X - Polynomial.C L[j.val])]
                rw [h1, ← List.prod_ofFn]
                have hlist : List.ofFn (fun i : Fin L.length => Polynomial.X - Polynomial.C L[i.val]) =
                    L.map (fun a => Polynomial.X - Polynomial.C a) := by
                  apply List.ext_getElem
                  · simp
                  · intro k h1 h2; simp
                rw [hlist]
                simp [L]
              exact hprod_eq.symm)
          · convert hmul.symm using 2
            refine Finset.prod_congr rfl fun i _ => ?_
            split_ifs with hi <;> rfl
    let s : ℕ → ℝ := fun n => Classical.choose (hrep n)
    let v : ℕ → Fin d → ℝ × ℝ := fun n => Classical.choose (Classical.choose_spec (hrep n))
    have hv_unit : ∀ n i, (v n i).1 ^ 2 + (v n i).2 ^ 2 = 1 :=
      fun n => (Classical.choose_spec (Classical.choose_spec (hrep n))).1
    have hPseq_eq : ∀ n, Pseq n = Polynomial.C (s n) *
        ∏ i : Fin d, (Polynomial.C (v n i).1 * Polynomial.X - Polynomial.C (v n i).2) :=
      fun n => (Classical.choose_spec (Classical.choose_spec (hrep n))).2
    -- Unit circle S¹ ⊂ ℝ × ℝ is compact, hence K_d := (Fin d → S¹) is compact!
    let S1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1}
    have hS1_compact : IsCompact S1 := by
      have hclosed : IsClosed S1 :=
        isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      have hbdd : Bornology.IsBounded S1 := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
        refine ⟨1, fun p hp => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        have hp' : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
        have hp1 : p.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.2, hp']
        have hp2 : p.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.1, hp']
        have ha1 : |p.1| ≤ 1 := by by_contra h; push Not at h; nlinarith [sq_abs p.1, hp1]
        have ha2 : |p.2| ≤ 1 := by by_contra h; push Not at h; nlinarith [sq_abs p.2, hp2]
        exact max_le (by simpa [Real.norm_eq_abs] using ha1) (by simpa [Real.norm_eq_abs] using ha2)
      exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
    let Kd : Set (Fin d → ℝ × ℝ) := Set.pi Set.univ (fun _ => S1)
    have hKd_compact : IsCompact Kd := isCompact_univ_pi fun _ => hS1_compact
    have hv_mem : ∀ n, v n ∈ Kd := fun n i _ => hv_unit n i
    obtain ⟨v0, hv0_mem, φ, hφ_mono, hφ_tend⟩ := hKd_compact.tendsto_subseq hv_mem
    let Q : (Fin d → ℝ × ℝ) → Polynomial ℝ := fun w =>
      ∏ i : Fin d, (Polynomial.C (w i).1 * Polynomial.X - Polynomial.C (w i).2)
    -- Every coefficient of Q(w) is continuous in w
    have hQ_cont : ∀ k : ℕ, Continuous (fun w : Fin d → ℝ × ℝ => (Q w).coeff k) := by
      suffices ∀ (S : Finset (Fin d)) (k : ℕ),
          Continuous (fun w : Fin d → ℝ × ℝ =>
            (∏ i ∈ S, (Polynomial.C (w i).1 * Polynomial.X - Polynomial.C (w i).2)).coeff k) from
        this Finset.univ
      intro S
      induction S using Finset.induction_on with
      | empty => intro k; simp only [Finset.prod_empty]; exact continuous_const
      | insert a S ha ih =>
        intro k
        simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]
        apply continuous_finsetSum
        intro p _
        apply Continuous.mul _ (ih p.2)
        have hlin : (fun w : Fin d → ℝ × ℝ =>
            (Polynomial.C (w a).1 * Polynomial.X - Polynomial.C (w a).2).coeff p.1) =
            if p.1 = 1 then (fun w => (w a).1) else if p.1 = 0 then (fun w => -(w a).2) else fun _ => 0 := by
          funext w
          cases p.1 with
          | zero => simp
          | succ n =>
            cases n with
            | zero => simp
            | succ n' => simp
        rw [hlin]
        split_ifs
        · exact continuous_fst.comp (continuous_apply a)
        · exact (continuous_snd.comp (continuous_apply a)).neg
        · exact continuous_const
    have hQ0_ne : Q v0 ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _ h0
      have hc0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) h0
      have hc1 := congrArg (fun p : Polynomial ℝ => p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
        Polynomial.coeff_X_one, Polynomial.coeff_C_zero, Polynomial.coeff_C_succ, mul_zero,
        mul_one, zero_sub, sub_zero, Polynomial.coeff_zero, neg_eq_zero] at hc0 hc1
      have hunit : (v0 i).1 ^ 2 + (v0 i).2 ^ 2 = 1 := hv0_mem i (Set.mem_univ i)
      rw [hc0, hc1] at hunit; norm_num at hunit
    have hex_k0 : ∃ k0 : ℕ, (Q v0).coeff k0 ≠ 0 := by
      by_contra h0; push Not at h0; apply hQ0_ne; ext k; rw [Polynomial.coeff_zero]; exact h0 k
    obtain ⟨k0, hk0⟩ := hex_k0
    have hQtend : ∀ k, Filter.Tendsto (fun n => (Q (v (φ n))).coeff k) Filter.atTop (nhds ((Q v0).coeff k)) :=
      fun k => (hQ_cont k).continuousAt.tendsto.comp hφ_tend
    have hPtend : ∀ k, Filter.Tendsto (fun n => (Pseq (φ n)).coeff k) Filter.atTop (nhds (P.coeff k)) :=
      fun k => (htend k).comp hφ_mono.tendsto_atTop
    have hs_tend : Filter.Tendsto (fun n => s (φ n)) Filter.atTop (nhds (P.coeff k0 / (Q v0).coeff k0)) := by
      have hdiv := (hPtend k0).div (hQtend k0) hk0
      refine hdiv.congr' ?_
      have hev : ∀ᶠ n in Filter.atTop, (Q (v (φ n))).coeff k0 ≠ 0 :=
        (hQtend k0).eventually_ne hk0
      filter_upwards [hev] with n hn
      show (Pseq (φ n)).coeff k0 / (Q (v (φ n))).coeff k0 = s (φ n)
      rw [hPseq_eq (φ n), Polynomial.coeff_C_mul, mul_div_cancel_right₀ _ hn]
    set s0 : ℝ := P.coeff k0 / (Q v0).coeff k0
    have hP_eq : P = Polynomial.C s0 * Q v0 := by
      ext k
      rw [Polynomial.coeff_C_mul]
      have ht1 := hPtend k
      have ht2 : Filter.Tendsto (fun n => (Pseq (φ n)).coeff k) Filter.atTop (nhds (s0 * (Q v0).coeff k)) := by
        have hmul := hs_tend.mul (hQtend k)
        refine hmul.congr fun n => ?_
        rw [hPseq_eq (φ n), Polynomial.coeff_C_mul]
      exact tendsto_nhds_unique ht1 ht2
    rw [hP_eq]
    apply Polynomial.Splits.C_mul
    apply Polynomial.Splits.prod
    intro i _
    by_cases ha : (v0 i).1 = 0
    · rw [ha, map_zero, zero_mul, zero_sub]; exact (Polynomial.Splits.C _).neg
    · have hfac : Polynomial.C (v0 i).1 * Polynomial.X - Polynomial.C (v0 i).2 =
          Polynomial.C (v0 i).1 * (Polynomial.X - Polynomial.C ((v0 i).2 / (v0 i).1)) := by
        rw [mul_sub, ← map_mul, mul_div_cancel₀ _ ha]
      rw [hfac]
      exact Polynomial.Splits.C_mul (Polynomial.Splits.X_sub_C _) _

private lemma coeff_comp_C_mul_X (p : Polynomial ℝ) (c : ℝ) (k : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff k = p.coeff k * c ^ k := by
  conv_lhs => rw [p.as_sum_range]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ p.natDegree
  · rw [Finset.sum_eq_single k]
    · rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro i _ hne
      rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne.symm, mul_zero]
    · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    apply Finset.sum_eq_zero; intro i hi
    have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

private lemma natDegree_C_mul_X_add_C {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
  have h1 : (Polynomial.C a * Polynomial.X).natDegree = 1 := by
    simpa using Polynomial.natDegree_C_mul_X_pow 1 a ha
  have h2 : (Polynomial.C b).natDegree < (Polynomial.C a * Polynomial.X).natDegree := by
    rw [Polynomial.natDegree_C, h1]; omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]

private lemma szegoComp_comp_neg_X (m : ℕ) (A B : Polynomial ℝ) :
    szegoComp m (A.comp (-Polynomial.X)) B = (szegoComp m A B).comp (-Polynomial.X) := by
  ext r
  have hcomp_coeff : ∀ (p : Polynomial ℝ) (k : ℕ),
      (p.comp (-Polynomial.X)).coeff k = (-1 : ℝ) ^ k * p.coeff k := by
    intro p k
    have hneg : -Polynomial.X = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
    rw [hneg, coeff_comp_C_mul_X]
    ring
  rw [coeff_szegoComp, hcomp_coeff, coeff_szegoComp]
  by_cases hr : r ≤ m
  · rw [ite_eq_left hr, ite_eq_left hr]
    unfold normCoeff
    rw [hcomp_coeff, Nat.sub_sub_self hr]
    ring
  · rw [ite_eq_right hr, ite_eq_right hr, mul_zero]

/-- Szegő's Composition Theorem: if `A` and `B` are real-rooted of degree `≤ m` and all roots
of `A` lie on one closed half-line (`≤ 0` or `≥ 0`), then `szegoComp m A B` is real-rooted. -/
private lemma bls_szego_realRooted {m : ℕ} {A B : Polynomial ℝ}
    (hAdeg : A.natDegree ≤ m) (hBdeg : B.natDegree ≤ m)
    (hAR : IsRealRooted A) (hBR : IsRealRooted B)
    (hAsign : (∀ r ∈ A.roots, r ≤ 0) ∨ (∀ r ∈ A.roots, 0 ≤ r)) :
    IsRealRooted (szegoComp m A B) := by
  -- First reduce to the case ∀ r ∈ A.roots, r ≤ 0
  suffices hneg : ∀ (m : ℕ) (A B : Polynomial ℝ),
      A.natDegree ≤ m → B.natDegree ≤ m → IsRealRooted A → IsRealRooted B →
      (∀ r ∈ A.roots, r ≤ 0) → IsRealRooted (szegoComp m A B) by
    rcases hAsign with hle | hge
    · exact hneg m A B hAdeg hBdeg hAR hBR hle
    · let A' := A.comp (-Polynomial.X)
      have hA'deg : A'.natDegree ≤ m := by
        have hnegX : -Polynomial.X = Polynomial.C (-1 : ℝ) * Polynomial.X + Polynomial.C 0 := by simp
        have : A'.natDegree ≤ A.natDegree * 1 := by
          dsimp only [A']
          calc (A.comp (-Polynomial.X)).natDegree
              ≤ A.natDegree * (-Polynomial.X : Polynomial ℝ).natDegree := Polynomial.natDegree_comp_le
            _ = A.natDegree * 1 := by rw [hnegX, natDegree_C_mul_X_add_C (by norm_num)]
        omega
      have hA'R : IsRealRooted A' := Polynomial.Splits.comp_neg_X hAR
      have hA'le : ∀ r ∈ A'.roots, r ≤ 0 := by
        intro r hr
        by_cases hA0 : A = 0
        · simp [A', hA0] at hr
        · have hA'ne : A' ≠ 0 := by
            intro h0; apply hA0
            have := congrArg (fun p : Polynomial ℝ => p.comp (-Polynomial.X)) h0
            simp [A', Polynomial.comp_assoc] at this
            exact this
          have hrev : A.eval (-r) = 0 := by
            have := (Polynomial.mem_roots hA'ne).mp hr
            simpa [A', Polynomial.eval_comp] using this
          have hge' := hge (-r) ((Polynomial.mem_roots hA0).mpr hrev)
          linarith
      have hres := hneg m A' B hA'deg hBdeg hA'R hBR hA'le
      rw [szegoComp_comp_neg_X] at hres
      have hres3 : ((szegoComp m A B).comp (-Polynomial.X)).comp (-Polynomial.X) |>.Splits :=
        Polynomial.Splits.comp_neg_X hres
      rw [IsRealRooted]
      simpa [Polynomial.comp_assoc] using hres3
  -- Prove the ≤ 0 case via compactness limit of padded strictly-negative polynomials
  intro m A B hAdeg hBdeg hAR hBR hAle
  by_cases hA0 : A = 0
  · subst hA0
    have : szegoComp m 0 B = 0 := by ext r; simp [coeff_szegoComp, normCoeff]
    rw [this]; exact Polynomial.Splits.zero
  · -- Approximate A by A_n(t) = (t / (n+1) + 1)^(m - deg A) * A(t + 1/(n+1)), which has degree m and all roots < 0!
    let k := m - A.natDegree
    let Aseq : ℕ → Polynomial ℝ := fun n =>
      (Polynomial.C (((n : ℝ) + 1)⁻¹) * Polynomial.X + 1) ^ k *
        A.comp (Polynomial.X + Polynomial.C (((n : ℝ) + 1)⁻¹))
    let Pseq : ℕ → Polynomial ℝ := fun n => szegoComp m (Aseq n) B
    have hPseq_deg : ∀ n, (Pseq n).natDegree ≤ m := by
      intro n
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro r hr; rw [coeff_szegoComp, ite_eq_right (by omega)]
    have hPseq_R : ∀ n, IsRealRooted (Pseq n) := by
      intro n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlin_deg : (Polynomial.C (((n : ℝ) + 1)⁻¹) * Polynomial.X + 1).natDegree = 1 := by
        simpa using natDegree_C_mul_X_add_C (inv_ne_zero hn_pos.ne') 1
      have hlin_ne : Polynomial.C (((n : ℝ) + 1)⁻¹) * Polynomial.X + 1 ≠ 0 := by
        intro h0; rw [h0] at hlin_deg; simp at hlin_deg
      have hshift_ne : A.comp (Polynomial.X + Polynomial.C (((n : ℝ) + 1)⁻¹)) ≠ 0 := by
        intro h0; apply hA0
        have := congrArg (fun p : Polynomial ℝ => p.comp (Polynomial.X - Polynomial.C (((n : ℝ) + 1)⁻¹))) h0
        simp [Polynomial.comp_assoc] at this; exact this
      have hshift_deg : (A.comp (Polynomial.X + Polynomial.C (((n : ℝ) + 1)⁻¹))).natDegree = A.natDegree := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
      have hAseq_ne : Aseq n ≠ 0 := mul_ne_zero (pow_ne_zero k hlin_ne) hshift_ne
      have hAseq_deg : (Aseq n).natDegree = m := by
        dsimp only [Aseq]
        rw [Polynomial.natDegree_mul (pow_ne_zero k hlin_ne) hshift_ne,
            Polynomial.natDegree_pow, hlin_deg, mul_one, hshift_deg]
        omega
      have hAseq_R : IsRealRooted (Aseq n) := by
        apply Polynomial.Splits.mul
        · apply Polynomial.Splits.pow
          have hfac : Polynomial.C (((n : ℝ) + 1)⁻¹) * Polynomial.X + 1 =
              Polynomial.C (((n : ℝ) + 1)⁻¹) * (Polynomial.X + Polynomial.C ((n : ℝ) + 1)) := by
            rw [mul_add, ← map_mul, inv_mul_cancel₀ hn_pos.ne', map_one]
          rw [hfac]
          exact Polynomial.Splits.C_mul (Polynomial.Splits.X_add_C _) _
        · exact Polynomial.Splits.comp_X_add_C hAR _
      have hAseq_neg : ∀ r ∈ (Aseq n).roots, r < 0 := by
        intro r hr
        have hev : (Aseq n).eval r = 0 := (Polynomial.mem_roots hAseq_ne).mp hr
        simp only [Aseq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp] at hev
        rcases mul_eq_zero.mp hev with h1 | h2
        · have h1' := eq_zero_of_pow_eq_zero h1
          have hr_eq : r = -((n : ℝ) + 1) := by
            have hne := hn_pos.ne'
            field_simp [hne] at h1'
            linarith
          linarith
        · have hle' := hAle (r + ((n : ℝ) + 1)⁻¹) ((Polynomial.mem_roots hA0).mpr h2)
          have hinv : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr hn_pos
          linarith
      exact szego_realRooted_neg_strict hAseq_deg hBdeg hAseq_ne hAseq_R hAseq_neg hBR
    -- Show coefficient-wise convergence Aseq n → A, hence Pseq n → szegoComp m A B
    have hAtend : ∀ j : ℕ, Filter.Tendsto (fun n => (Aseq n).coeff j) Filter.atTop (nhds (A.coeff j)) := by
      have hinv_tend : Filter.Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹)) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hpow_tend : ∀ j : ℕ, Filter.Tendsto
          (fun n : ℕ => ((Polynomial.C (((n : ℝ) + 1)⁻¹) * Polynomial.X + 1) ^ k).coeff j)
          Filter.atTop (nhds ((1 : Polynomial ℝ).coeff j)) := by
        induction k with
        | zero => intro j; simp
        | succ k' ih =>
          intro j
          simp_rw [pow_succ, Polynomial.coeff_mul]
          have h1 : (1 : Polynomial ℝ).coeff j = ∑ x ∈ Finset.antidiagonal j,
              (1 : Polynomial ℝ).coeff x.1 * (1 : Polynomial ℝ).coeff x.2 := by
            have := congrArg (fun p : Polynomial ℝ => p.coeff j) (mul_one (1 : Polynomial ℝ))
            rw [Polynomial.coeff_mul] at this; exact this.symm
          rw [h1]
          apply tendsto_finsetSum
          intro x _
          apply (ih x.1).mul
          cases x.2 with
          | zero => simp
          | succ r =>
            cases r with
            | zero =>
              have h10 : (1 : Polynomial ℝ).coeff 1 = 0 := by
                rw [Polynomial.coeff_one, ite_eq_right (by omega : 1 ≠ 0)]
              have hcoeff1 : ∀ n : ℕ, (Polynomial.C (((n : ℝ) + 1)⁻¹) * Polynomial.X + 1).coeff 1 =
                  ((n : ℝ) + 1)⁻¹ := fun n => by
                rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
                    h10, add_zero]
              simp_rw [hcoeff1, h10]
              exact hinv_tend
            | succ r' => simp
      have hshift_tend : ∀ j : ℕ, Filter.Tendsto
          (fun n : ℕ => (A.comp (Polynomial.X + Polynomial.C (((n : ℝ) + 1)⁻¹))).coeff j)
          Filter.atTop (nhds (A.coeff j)) := by
        intro j
        have hpoly : ∀ ε : ℝ, (A.comp (Polynomial.X + Polynomial.C ε)).coeff j =
            ∑ i ∈ Finset.range (A.natDegree + 1),
              A.coeff i * (if j ≤ i then (Nat.choose i j : ℝ) * ε ^ (i - j) else 0) := by
          intro ε
          conv_lhs => rw [A.as_sum_range]
          rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul, add_pow, Polynomial.finsetSum_coeff]
          congr 1
          have hterm_c : ∀ l : ℕ,
              (Polynomial.X ^ l * Polynomial.C ε ^ (i - l) * (Nat.choose i l : Polynomial ℝ)).coeff j =
              if l = j then (Nat.choose i l : ℝ) * ε ^ (i - l) else 0 := by
            intro l
            have heq : Polynomial.X ^ l * Polynomial.C ε ^ (i - l) * (Nat.choose i l : Polynomial ℝ) =
                Polynomial.C ((Nat.choose i l : ℝ) * ε ^ (i - l)) * Polynomial.X ^ l := by
              rw [← map_pow, ← Polynomial.C_eq_natCast, map_mul]; ring
            rw [heq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            by_cases hlj : l = j
            · subst hlj; simp
            · rw [ite_eq_right (Ne.symm hlj), ite_eq_right hlj, mul_zero]
          simp_rw [hterm_c]
          by_cases hji : j ≤ i
          · rw [ite_eq_left hji, Finset.sum_eq_single j]
            · rw [ite_eq_left rfl]
            · intro l _ hne; rw [ite_eq_right hne]
            · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
          · rw [ite_eq_right hji]
            apply Finset.sum_eq_zero; intro l hl
            have hli : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            rw [ite_eq_right (by omega)]
        simp_rw [hpoly]
        have hA_eq : A.coeff j = ∑ i ∈ Finset.range (A.natDegree + 1),
            A.coeff i * (if j ≤ i then (Nat.choose i j : ℝ) * (0 : ℝ) ^ (i - j) else 0) := by
          by_cases hj : j ≤ A.natDegree
          · rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hne
              split_ifs with hji
              · rw [zero_pow (by omega), mul_zero, mul_zero]
              · simp
            · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            symm; apply Finset.sum_eq_zero; intro i hi
            have hi' : i ≤ A.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [ite_eq_right (by omega), mul_zero]
        rw [hA_eq]
        apply tendsto_finsetSum; intro i _
        apply tendsto_const_nhds.mul
        split_ifs
        · exact tendsto_const_nhds.mul (hinv_tend.pow _)
        · exact tendsto_const_nhds
      intro j
      simp_rw [Aseq, Polynomial.coeff_mul]
      have h1 : A.coeff j = ∑ x ∈ Finset.antidiagonal j, (1 : Polynomial ℝ).coeff x.1 * A.coeff x.2 := by
        have := congrArg (fun p : Polynomial ℝ => p.coeff j) (one_mul A)
        rw [Polynomial.coeff_mul] at this; exact this.symm
      rw [h1]
      apply tendsto_finsetSum; intro x _
      exact (hpow_tend x.1).mul (hshift_tend x.2)
    have hPtend : ∀ r : ℕ, Filter.Tendsto (fun n => (Pseq n).coeff r) Filter.atTop
        (nhds ((szegoComp m A B).coeff r)) := by
      intro r
      simp_rw [Pseq, coeff_szegoComp]
      split_ifs with hr
      · unfold normCoeff
        have ht := hAtend (m - (m - r))
        exact (tendsto_const_nhds.mul (ht.div_const _)).mul tendsto_const_nhds
      · exact tendsto_const_nhds
    exact bls_isRealRooted_of_tendsto hPseq_deg hPseq_R hPtend

/-! ### Section 5: Proof of Lemma 2.4 -/

private lemma szegoComp_add_C_left {m : ℕ} (A B : Polynomial ℝ) (ε : ℝ) :
    szegoComp m (A + Polynomial.C ε) B = szegoComp m A B + Polynomial.C (ε * B.eval 0) := by
  ext r
  rw [coeff_szegoComp, Polynomial.coeff_add, coeff_szegoComp]
  cases r with
  | zero =>
    rw [ite_eq_left (Nat.zero_le m), ite_eq_left (Nat.zero_le m), Nat.sub_zero, Polynomial.coeff_C_zero,
        ← Polynomial.coeff_zero_eq_eval_zero]
    unfold normCoeff
    simp [Nat.choose_self]
    ring
  | succ r =>
    rw [Polynomial.coeff_C_succ, add_zero]
    by_cases hr : r + 1 ≤ m
    · rw [ite_eq_left hr, ite_eq_left hr]
      unfold normCoeff
      rw [Nat.sub_sub_self hr, Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero]
    · rw [ite_eq_right hr, ite_eq_right hr]

private lemma exists_perturb_pos_nodup {M : ℕ} (hM : 1 ≤ M) {A : Polynomial ℝ}
    (hAdeg : A.natDegree = M) (hAR : IsRealRooted A) (hAnd : A.roots.Nodup)
    (hApos : ∀ r ∈ A.roots, 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ →
      (A + Polynomial.C ε).natDegree = M ∧
      IsRealRooted (A + Polynomial.C ε) ∧
      ∀ r ∈ (A + Polynomial.C ε).roots, 0 < r := by
  classical
  have hAne : A ≠ 0 := fun h => by subst h; simp at hAdeg; omega
  have hcard : A.roots.card = M := (Polynomial.splits_iff_card_roots.mp hAR).trans hAdeg
  let S := A.roots.toFinset
  have hScard : S.card = M := by rw [Multiset.toFinset_card_of_nodup hAnd, hcard]
  let L : List ℝ := S.sort (· ≤ ·)
  have hLlen : L.length = M := by rw [Finset.length_sort, hScard]
  have hLsorted : L.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort S (· ≤ ·)
    have hnd := S.sort_nodup (· ≤ ·)
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have h1 := List.pairwise_iff_getElem.mp hle a b ha hb hab
    refine lt_of_le_of_ne h1 fun heq => ?_
    have hne : a ≠ b := by omega
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hfin : (⟨a, ha⟩ : Fin L.length) = ⟨b, hb⟩ := hinj heq
    exact hne (congrArg Fin.val hfin)
  have hLmem : ∀ x, x ∈ L ↔ x ∈ A.roots := fun x =>
    (Finset.mem_sort (· ≤ ·)).trans Multiset.mem_toFinset
  let a : Fin M → ℝ := fun i => L[i.val]'(by omega)
  have ha_mono : StrictMono a := fun i j hij =>
    List.pairwise_iff_getElem.mp hLsorted i.val j.val (by omega) (by omega) hij
  have ha_pos : ∀ i : Fin M, 0 < a i := fun i =>
    hApos _ ((hLmem _).mp (List.getElem_mem (by omega)))
  have hA_fac : ∀ x : ℝ, A.eval x = A.leadingCoeff * ∏ i : Fin M, (x - a i) := by
    intro x
    have h1 := hAR.eq_prod_roots
    have hlist : A.roots = (List.ofFn a : Multiset ℝ) := by
      have h1' : (List.ofFn a : Multiset ℝ) = (L : Multiset ℝ) := by
        congr 1
        apply List.ext_getElem
        · simp [hLlen]
        · intro k h1 h2; simp [a]
      have hndL : (L : Multiset ℝ).Nodup := S.sort_nodup (· ≤ ·)
      rw [h1']
      apply Multiset.ext.mpr
      intro y
      by_cases hy : y ∈ A.roots
      · rw [Multiset.count_eq_one_of_mem hAnd hy,
            Multiset.count_eq_one_of_mem hndL ((hLmem y).mpr hy)]
      · rw [Multiset.count_eq_zero.mpr hy,
            Multiset.count_eq_zero.mpr (fun h => hy ((hLmem y).mp h))]
    conv_lhs => rw [h1, hlist]
    simp only [Polynomial.eval_mul, Polynomial.eval_C,
      Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn, Function.comp_def,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  -- Pick M + 1 strictly positive test points x_0 < a_0 < x_1 < a_1 < ... < a_{M-1} < x_M
  let x : Fin (M + 1) → ℝ := fun j =>
    if h0 : j.val = 0 then a ⟨0, by omega⟩ / 2
    else if hM' : j.val = M then a ⟨M - 1, by omega⟩ + 1
    else (a ⟨j.val - 1, by omega⟩ + a ⟨j.val, by omega⟩) / 2
  have hx_pos : ∀ j : Fin (M + 1), 0 < x j := by
    intro j; dsimp only [x]
    split_ifs with h0 hM'
    · linarith [ha_pos ⟨0, by omega⟩]
    · linarith [ha_pos ⟨M - 1, by omega⟩]
    · linarith [ha_pos ⟨j.val - 1, by omega⟩, ha_pos ⟨j.val, by omega⟩]
  have hx_lt_a : ∀ i : Fin M, x ⟨i.val, by omega⟩ < a i := by
    intro i; dsimp only [x]
    by_cases h0 : i.val = 0
    · rw [dite_eq_left h0]
      have hai : a i = a ⟨0, by omega⟩ := congrArg a (Fin.ext h0)
      rw [hai]; linarith [ha_pos ⟨0, by omega⟩]
    · rw [dite_eq_right h0, dite_eq_right (by omega)]
      have hlt : a ⟨i.val - 1, by omega⟩ < a i :=
        ha_mono (show (⟨i.val - 1, by omega⟩ : Fin M) < i from by simp [Fin.lt_def]; omega)
      have heq : (⟨i.val, by omega⟩ : Fin M) = i := Fin.ext rfl
      rw [heq]; linarith
  have ha_lt_x : ∀ i : Fin M, a i < x ⟨i.val + 1, by omega⟩ := by
    intro i; dsimp only [x]
    rw [dite_eq_right (by omega)]
    by_cases hM' : i.val + 1 = M
    · rw [dite_eq_left hM']
      have hai : a i = a ⟨M - 1, by omega⟩ := congrArg a (Fin.ext (by dsimp; omega))
      rw [hai]; linarith
    · rw [dite_eq_right hM']
      have hlt : a i < a ⟨i.val + 1, by omega⟩ :=
        ha_mono (Fin.lt_def.mpr (by simp))
      have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin M) = i := Fin.ext (by simp)
      rw [heq]; linarith
  have hx_mono : StrictMono x := by
    intro j₁ j₂ hlt
    have h1 : x j₁ < a ⟨j₁.val, by omega⟩ := hx_lt_a ⟨j₁.val, by omega⟩
    have h2 : a ⟨j₂.val - 1, by omega⟩ < x j₂ := by
      have := ha_lt_x ⟨j₂.val - 1, by omega⟩
      have heq : (⟨j₂.val - 1 + 1, by omega⟩ : Fin (M + 1)) = j₂ := Fin.ext (by simp; omega)
      rwa [heq] at this
    have hle : a ⟨j₁.val, by omega⟩ ≤ a ⟨j₂.val - 1, by omega⟩ := by
      rcases Nat.eq_or_lt_of_le (by omega : j₁.val ≤ j₂.val - 1) with heq | hlt'
      · have hfin : (⟨j₁.val, by omega⟩ : Fin M) = ⟨j₂.val - 1, by omega⟩ := Fin.ext heq
        rw [hfin]
      · exact le_of_lt (ha_mono hlt')
    linarith
  have hAx_sign : ∀ i : Fin M, A.eval (x ⟨i.val, by omega⟩) * A.eval (x ⟨i.val + 1, by omega⟩) < 0 := by
    intro i
    rw [hA_fac, hA_fac]
    have hlc2 : 0 < A.leadingCoeff ^ 2 := sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hAne)
    have hrew : (A.leadingCoeff * ∏ k : Fin M, (x ⟨i.val, by omega⟩ - a k)) *
        (A.leadingCoeff * ∏ k : Fin M, (x ⟨i.val + 1, by omega⟩ - a k)) =
        A.leadingCoeff ^ 2 * ∏ k : Fin M, ((x ⟨i.val, by omega⟩ - a k) * (x ⟨i.val + 1, by omega⟩ - a k)) := by
      rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← sq]
    rw [hrew]
    apply mul_neg_of_pos_of_neg hlc2
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    apply mul_neg_of_neg_of_pos
    · have h1 := hx_lt_a i
      have h2 := ha_lt_x i
      nlinarith
    · apply Finset.prod_pos
      intro k hk
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hki) with hlt | hgt
      · have h1 : a k < x ⟨i.val, by omega⟩ := by
          have := ha_lt_x k
          have hle : x ⟨k.val + 1, by omega⟩ ≤ x ⟨i.val, by omega⟩ := by
            rcases Nat.eq_or_lt_of_le (by omega : k.val + 1 ≤ i.val) with heq | hlt'
            · have hfin : (⟨k.val + 1, by omega⟩ : Fin (M + 1)) = ⟨i.val, by omega⟩ := Fin.ext heq
              rw [hfin]
            · exact le_of_lt (hx_mono hlt')
          linarith
        have h2 : a k < x ⟨i.val + 1, by omega⟩ := lt_trans h1 (hx_mono (Nat.lt_succ_self _))
        nlinarith
      · have h2 : x ⟨i.val + 1, by omega⟩ < a k := by
          have := hx_lt_a k
          have hle : x ⟨i.val + 1, by omega⟩ ≤ x ⟨k.val, by omega⟩ := by
            rcases Nat.eq_or_lt_of_le (by omega : i.val + 1 ≤ k.val) with heq | hlt'
            · have hfin : (⟨i.val + 1, by omega⟩ : Fin (M + 1)) = ⟨k.val, by omega⟩ := Fin.ext heq
              rw [hfin]
            · exact le_of_lt (hx_mono hlt')
          linarith
        have h1 : x ⟨i.val, by omega⟩ < a k := lt_trans (hx_mono (Nat.lt_succ_self _)) h2
        nlinarith
  have hAx_ne : ∀ j : Fin (M + 1), A.eval (x j) ≠ 0 := by
    intro j h0
    rw [hA_fac] at h0
    have hprod0 := (mul_eq_zero.mp h0).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hAne)
    rw [Finset.prod_eq_zero_iff] at hprod0
    obtain ⟨i, _, hi⟩ := hprod0
    have heq : x j = a i := sub_eq_zero.mp hi
    by_cases hji : j.val ≤ i.val
    · have hle : x j ≤ x ⟨i.val, by omega⟩ := by
        rcases Nat.eq_or_lt_of_le hji with h1 | h1
        · have hj_eq : j = ⟨i.val, by omega⟩ := Fin.ext h1
          rw [hj_eq]
        · exact le_of_lt (hx_mono h1)
      linarith [hx_lt_a i]
    · have hle : x ⟨i.val + 1, by omega⟩ ≤ x j := by
        rcases Nat.eq_or_lt_of_le (by omega : i.val + 1 ≤ j.val) with h1 | h1
        · have hj_eq : (⟨i.val + 1, by omega⟩ : Fin (M + 1)) = j := Fin.ext h1
          rw [hj_eq]
        · exact le_of_lt (hx_mono h1)
      linarith [ha_lt_x i]
  let vals : Finset ℝ := Finset.univ.image (fun j : Fin (M + 1) => |A.eval (x j)|)
  have hvals_ne : vals.Nonempty := ⟨|A.eval (x 0)|, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let δ := vals.min' hvals_ne
  have hδ_pos : 0 < δ := by
    have hmem := Finset.min'_mem vals hvals_ne
    rw [Finset.mem_image] at hmem
    obtain ⟨j, _, hj⟩ := hmem
    dsimp only [δ]
    rw [← hj]
    exact abs_pos.mpr (hAx_ne j)
  refine ⟨δ, hδ_pos, fun ε hε => ?_⟩
  have hdeg_eq : (A + Polynomial.C ε).natDegree = M := by
    have hC_deg : (Polynomial.C ε).natDegree < A.natDegree := by
      rw [Polynomial.natDegree_C, hAdeg]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hC_deg, hAdeg]
  have hne_ε : A + Polynomial.C ε ≠ 0 := fun h => by rw [h] at hdeg_eq; simp at hdeg_eq; omega
  have hsign_ε : ∀ i : Fin M,
      (A + Polynomial.C ε).eval (x ⟨i.val, by omega⟩) *
        (A + Polynomial.C ε).eval (x ⟨i.val + 1, by omega⟩) < 0 := by
    intro i
    have h1_lt : |ε| < |A.eval (x ⟨i.val, by omega⟩)| :=
      lt_of_lt_of_le hε (Finset.min'_le vals _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have h2_lt : |ε| < |A.eval (x ⟨i.val + 1, by omega⟩)| :=
      lt_of_lt_of_le hε (Finset.min'_le vals _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hsame : ∀ a b : ℝ, |b| < |a| → 0 < a * (a + b) := fun a b hab => by
      have h1 : |a * b| < a ^ 2 := by
        rw [← sq_abs a, abs_mul, sq]
        exact mul_lt_mul_of_pos_left hab (abs_pos.mpr (by intro h0; rw [h0, abs_zero] at hab; linarith [abs_nonneg b]))
      linarith [neg_lt_of_abs_lt h1]
    have hs1 := hsame (A.eval (x ⟨i.val, by omega⟩)) ε h1_lt
    have hs2 := hsame (A.eval (x ⟨i.val + 1, by omega⟩)) ε h2_lt
    have hprod := hAx_sign i
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    nlinarith
  have hroot_ex : ∀ i : Fin M, ∃ r : ℝ,
      x ⟨i.val, by omega⟩ < r ∧ r < x ⟨i.val + 1, by omega⟩ ∧ (A + Polynomial.C ε).eval r = 0 := by
    intro i
    set f := A + Polynomial.C ε
    have hlt : x ⟨i.val, by omega⟩ < x ⟨i.val + 1, by omega⟩ := hx_mono (Nat.lt_succ_self _)
    have hs := hsign_ε i
    rcases mul_neg_iff.mp hs with ⟨hpos1, hneg2⟩ | ⟨hneg1, hpos2⟩
    · obtain ⟨r, ⟨hr1, hr2⟩, hreq⟩ :=
        intermediate_value_Icc' hlt.le f.continuous.continuousOn ⟨hneg2.le, hpos1.le⟩
      have hr1' : x ⟨i.val, by omega⟩ < r := lt_of_le_of_ne hr1 (fun h => by rw [← h] at hreq; linarith)
      have hr2' : r < x ⟨i.val + 1, by omega⟩ := lt_of_le_of_ne hr2 (fun h => by rw [h] at hreq; linarith)
      exact ⟨r, hr1', hr2', hreq⟩
    · obtain ⟨r, ⟨hr1, hr2⟩, hreq⟩ :=
        intermediate_value_Icc hlt.le f.continuous.continuousOn ⟨hneg1.le, hpos2.le⟩
      have hr1' : x ⟨i.val, by omega⟩ < r := lt_of_le_of_ne hr1 (fun h => by rw [← h] at hreq; linarith)
      have hr2' : r < x ⟨i.val + 1, by omega⟩ := lt_of_le_of_ne hr2 (fun h => by rw [h] at hreq; linarith)
      exact ⟨r, hr1', hr2', hreq⟩
  let rfun : Fin M → ℝ := fun i => Classical.choose (hroot_ex i)
  have hrfun_spec : ∀ i : Fin M,
      x ⟨i.val, by omega⟩ < rfun i ∧ rfun i < x ⟨i.val + 1, by omega⟩ ∧
        (A + Polynomial.C ε).eval (rfun i) = 0 := fun i => Classical.choose_spec (hroot_ex i)
  have hrfun_mono : StrictMono rfun := by
    intro i j hij
    have h1 := (hrfun_spec i).2.1
    have h2 := (hrfun_spec j).1
    have hle : x ⟨i.val + 1, by omega⟩ ≤ x ⟨j.val, by omega⟩ := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hij) with heq | hlt'
      · have hfin : (⟨i.val + 1, by omega⟩ : Fin (M + 1)) = ⟨j.val, by omega⟩ := Fin.ext heq
        rw [hfin]
      · exact le_of_lt (hx_mono hlt')
    linarith
  let Rfin : Finset ℝ := Finset.univ.image rfun
  have hRsub : Rfin.val ≤ (A + Polynomial.C ε).roots := by
    rw [Multiset.le_iff_count]
    intro r
    by_cases hr : r ∈ Rfin
    · rw [Multiset.count_eq_one_of_mem Rfin.nodup hr]
      rw [Finset.mem_image] at hr
      obtain ⟨i, _, rfl⟩ := hr
      exact Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hne_ε).mpr (hrfun_spec i).2.2)
    · rw [Multiset.count_eq_zero.mpr hr]; exact Nat.zero_le _
  have hRcard : Rfin.card = M := by
    rw [Finset.card_image_of_injective _ hrfun_mono.injective, Finset.card_fin]
  have hroots_eq : (A + Polynomial.C ε).roots = Rfin.val := by
    have hle1 : Rfin.val.card ≤ (A + Polynomial.C ε).roots.card := Multiset.card_le_card hRsub
    have hle2 : (A + Polynomial.C ε).roots.card ≤ M := hdeg_eq ▸ Polynomial.card_roots' _
    have hc : Rfin.val.card = M := hRcard
    exact (Multiset.eq_of_le_of_card_le hRsub (by omega)).symm
  refine ⟨hdeg_eq, ?_, ?_⟩
  · rw [IsRealRooted, Polynomial.splits_iff_card_roots, hroots_eq, hdeg_eq]; exact hRcard
  · intro r hr
    rw [hroots_eq] at hr
    rw [Finset.mem_val, Finset.mem_image] at hr
    obtain ⟨i, _, rfl⟩ := hr
    exact lt_trans (hx_pos _) (hrfun_spec i).1

private lemma not_isRealRooted_binomial {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hpos : 0 < a * b) :
    ¬ IsRealRooted (Polynomial.C a * Polynomial.X ^ m + Polynomial.C b) := by
  intro hR
  set Q := Polynomial.C a * Polynomial.X ^ m + Polynomial.C b
  have hQdeg : Q.natDegree = m := by
    have h1 : (Polynomial.C a * Polynomial.X ^ m).natDegree = m := Polynomial.natDegree_C_mul_X_pow m a ha
    have h2 : (Polynomial.C b).natDegree < (Polynomial.C a * Polynomial.X ^ m).natDegree := by
      rw [Polynomial.natDegree_C, h1]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]
  have hQne : Q ≠ 0 := fun h => by rw [h] at hQdeg; simp at hQdeg; omega
  have hcard : Q.roots.card = m := (Polynomial.splits_iff_card_roots.mp hR).trans hQdeg
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · -- Even m = k + k: no real roots at all!
    have hno_root : ∀ x : ℝ, Q.eval x ≠ 0 := by
      intro x h0
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at h0
      have hsq : 0 ≤ x ^ (k + k) := by rw [← two_mul, pow_mul]; positivity
      have hmul : a * (a * x ^ (k + k) + b) = a ^ 2 * x ^ (k + k) + a * b := by ring
      have ha2 : 0 ≤ a ^ 2 * x ^ (k + k) := mul_nonneg (sq_nonneg a) hsq
      rw [h0, mul_zero] at hmul
      linarith
    obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Q.roots.card)
    exact hno_root r ((Polynomial.mem_roots hQne).mp hr)
  · -- Odd m = 2*k + 1 ≥ 3: at most 1 simple real root!
    have hk1 : 1 ≤ k := by omega
    have huniq : ∀ x y : ℝ, Q.eval x = 0 → Q.eval y = 0 → x = y := by
      intro x y hx hy
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at hx hy
      have heq : x ^ (2 * k + 1) = y ^ (2 * k + 1) := by
        apply mul_left_cancel₀ ha; linarith
      exact (Odd.strictMono_pow ⟨k, rfl⟩).injective heq
    have hsimple : ∀ x : ℝ, Q.eval x = 0 → Q.rootMultiplicity x ≤ 1 := by
      intro x hx
      have hx0 : x ≠ 0 := by
        intro h0; subst h0
        simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X] at hx
        rw [zero_pow (by omega : 2 * k + 1 ≠ 0), mul_zero, zero_add] at hx
        exact hb hx
      have hder_ne : Q.derivative.eval x ≠ 0 := by
        have hder : Q.derivative = Polynomial.C (a * ((2 * k + 1 : ℕ) : ℝ)) * Polynomial.X ^ (2 * k) := by
          simp only [Q, Polynomial.derivative_add, Polynomial.derivative_C_mul,
            Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero, Polynomial.C_eq_natCast]
          have hsub : 2 * k + 1 - 1 = 2 * k := by omega
          rw [hsub, map_mul, Polynomial.C_eq_natCast]
          ring
        rw [hder, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        exact mul_ne_zero (mul_ne_zero ha (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero _ hx0)
      by_contra hgt
      push Not at hgt
      have hge := rootMultiplicity_derivative_ge hQne x
      have hpos_der : 0 < Q.derivative.rootMultiplicity x := by omega
      have hder_ne0 : Q.derivative ≠ 0 := derivative_ne_zero_of_natDegree_pos (by omega)
      exact hder_ne ((Polynomial.rootMultiplicity_pos hder_ne0).mp hpos_der)
    obtain ⟨r0, hr0⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Q.roots.card)
    have hr0_ev : Q.eval r0 = 0 := (Polynomial.mem_roots hQne).mp hr0
    have htf : Q.roots.toFinset = {r0} := by
      ext y; simp only [Multiset.mem_toFinset, Finset.mem_singleton]
      constructor
      · intro hy; exact huniq y r0 ((Polynomial.mem_roots hQne).mp hy) hr0_ev
      · rintro rfl; exact hr0
    rw [card_roots_eq_sum_rootMultiplicity, htf, Finset.sum_singleton] at hcard
    have := hsimple r0 hr0_ev
    omega

/-- Lemma 2.4: Strict simplicity of nonzero roots in Schur–Szegő compositions. -/
theorem proof_lem_2_4_szego_simple
    {M : ℕ} (hM : 1 ≤ M)
    (A B : Polynomial ℝ)
    (hAdeg : A.natDegree = M) (hAR : IsRealRooted A) (hAnd : A.roots.Nodup)
    (hApos : ∀ r ∈ A.roots, 0 < r)
    (hBdeg : B.natDegree = M) (hBR : IsRealRooted B)
    (hBmono : ¬ ∃ c : ℝ, B = Polynomial.C c * Polynomial.X ^ M) :
    ∀ w : ℝ, w ≠ 0 → (szegoComp M A B).eval w = 0 →
      (szegoComp M A B).derivative.eval w ≠ 0 := by
  induction M generalizing A B with
  | zero => omega
  | succ M ih =>
    intro w hw hroot hder
    cases M with
    | zero =>
      -- M + 1 = 1: szegoComp 1 A B has exact degree 1, so its derivative is nonzero constant!
      have hAne : A ≠ 0 := fun h => by subst h; simp at hAdeg
      have hBne : B ≠ 0 := fun h => by subst h; simp at hBdeg
      have hlcA : A.coeff 1 ≠ 0 := by
        change A.coeff (0 + 1) ≠ 0; rw [← hAdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hAne
      have hlcB : B.coeff 1 ≠ 0 := by
        change B.coeff (0 + 1) ≠ 0; rw [← hBdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hBne
      have hdeg1 : (szegoComp 1 A B).natDegree = 1 := by
        apply le_antisymm
        · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro r hr; rw [coeff_szegoComp, ite_eq_right (by omega)]
        · apply Polynomial.le_natDegree_of_ne_zero
          rw [coeff_szegoComp, ite_eq_left le_rfl]
          unfold normCoeff; simp [hlcA, hlcB]
      have hder_c : (szegoComp 1 A B).derivative = Polynomial.C ((szegoComp 1 A B).coeff 1) := by
        ext r
        rw [Polynomial.coeff_derivative]
        cases r with
        | zero => simp
        | succ r =>
          rw [Polynomial.coeff_C_succ]
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (szegoComp 1 A B).natDegree < r + 1 + 1),
              zero_mul]
      rw [hder_c, Polynomial.eval_C, coeff_szegoComp, ite_eq_left le_rfl] at hder
      unfold normCoeff at hder
      simp [hlcA, hlcB] at hder
    | succ M' =>
      -- Degree M' + 2 ≥ 2
      set D := M' + 2
      have hD2 : 2 ≤ D := by omega
      by_cases hB0 : B.eval 0 = 0
      · -- Case (b): B(0) = 0, factor out X
        have hBne : B ≠ 0 := fun h => by subst h; simp at hBdeg
        obtain ⟨B', hB'⟩ := Polynomial.dvd_iff_isRoot.mpr hB0
        rw [map_zero, sub_zero] at hB'
        have hB'ne : B' ≠ 0 := fun h => hBne (by rw [hB', h, mul_zero])
        have hB'deg : B'.natDegree = M' + 1 := by
          have := Polynomial.natDegree_X_mul hB'ne
          rw [← hB', hBdeg] at this; omega
        have hB'R : IsRealRooted B' := by
          have h1 := Polynomial.splits_iff_card_roots.mp hBR
          rw [hBdeg, hB', Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hB'ne),
              Polynomial.roots_X, Multiset.card_add, Multiset.card_singleton] at h1
          rw [IsRealRooted, Polynomial.splits_iff_card_roots, hB'deg]
          omega
        have hB'mono : ¬ ∃ c : ℝ, B' = Polynomial.C c * Polynomial.X ^ (M' + 1) := by
          rintro ⟨c, hc⟩
          apply hBmono
          refine ⟨c, ?_⟩
          rw [hB', hc]
          ring
        obtain ⟨hAd_deg, hAd_R, hAd_nd, hAd_pos⟩ :=
          bls_derivative_nodup_pos hD2 hAdeg hAR hAnd hApos
        set A' := Polynomial.C ((D : ℝ)⁻¹) * A.derivative
        have hDne : (D : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        have hA'deg : A'.natDegree = M' + 1 := by
          dsimp only [A']; rw [Polynomial.natDegree_C_mul hDne, hAd_deg]; omega
        have hA'R : IsRealRooted A' := Polynomial.Splits.C_mul hAd_R _
        have hA'roots : A'.roots = A.derivative.roots := Polynomial.roots_C_mul _ hDne
        have hA'nd : A'.roots.Nodup := hA'roots ▸ hAd_nd
        have hA'pos : ∀ r ∈ A'.roots, 0 < r := fun r hr => hAd_pos r (hA'roots ▸ hr)
        have hcomp_eq : szegoComp D A B = Polynomial.X * szegoComp (M' + 1) A' B' := by
          rw [hB']; exact bls_szegoComp_X_mul_right A B'
        rw [hcomp_eq] at hroot hder
        rw [Polynomial.eval_mul, Polynomial.eval_X] at hroot
        have hroot' : (szegoComp (M' + 1) A' B').eval w = 0 := (mul_eq_zero.mp hroot).resolve_left hw
        rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hroot', zero_add] at hder
        have hder' : (szegoComp (M' + 1) A' B').derivative.eval w = 0 :=
          (mul_eq_zero.mp hder).resolve_left hw
        exact ih (by omega) A' B' hA'deg hA'R hA'nd hA'pos hB'deg hB'R hB'mono w hw hroot' hder'
      · -- Case (a): B(0) ≠ 0, perturb A → A + C ε and take rescaled limit at w
        obtain ⟨δ, hδ_pos, hpert⟩ := exists_perturb_pos_nodup (by omega) hAdeg hAR hAnd hApos
        set F := szegoComp D A B
        have hAne : A ≠ 0 := fun h => by subst h; simp at hAdeg
        have hBne : B ≠ 0 := fun h => by subst h; simp at hBdeg
        have hFdeg : F.natDegree = D := by
          apply le_antisymm
          · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro r hr; rw [coeff_szegoComp, ite_eq_right (by omega)]
          · apply Polynomial.le_natDegree_of_ne_zero
            rw [coeff_szegoComp, ite_eq_left le_rfl]
            unfold normCoeff
            simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul, div_one, Nat.sub_zero]
            have hA_lc : A.coeff D ≠ 0 := by rw [← hAdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hAne
            have hB_lc : B.coeff D ≠ 0 := by rw [← hBdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hBne
            exact mul_ne_zero hA_lc hB_lc
        have hFne : F ≠ 0 := fun h => by rw [h] at hFdeg; simp at hFdeg
        set m := F.rootMultiplicity w
        have hm2 : 2 ≤ m := by
          have h1 : 1 ≤ m := (Polynomial.rootMultiplicity_pos hFne).mpr hroot
          obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
          have hqw : q.eval w = 0 := by
            have hd' := congrArg (Polynomial.eval w) (congrArg Polynomial.derivative hq)
            simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
              Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
              add_zero] at hd'
            linarith
          obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hqw
          have hdvd : (Polynomial.X - Polynomial.C w) ^ 2 ∣ F := by
            refine ⟨q', ?_⟩; rw [hq, hq']; ring
          exact (Polynomial.le_rootMultiplicity_iff hFne).mpr hdvd
        obtain ⟨G, hFG⟩ := Polynomial.pow_rootMultiplicity_dvd F w
        have hGw_ne : G.eval w ≠ 0 := by
          intro h0
          obtain ⟨G', hG'⟩ := Polynomial.dvd_iff_isRoot.mpr h0
          have hdvd : (Polynomial.X - Polynomial.C w) ^ (m + 1) ∣ F := by
            refine ⟨G', ?_⟩; rw [hFG, hG', pow_succ]; ring
          have hle := (Polynomial.le_rootMultiplicity_iff hFne).mpr hdvd
          omega
        set cm : ℝ := G.eval w
        let σ : ℝ := if 0 < B.eval 0 * cm then 1 else -1
        have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
        have hσ_pos : 0 < cm * (σ * B.eval 0) := by
          dsimp only [σ]
          split_ifs with h
          · linarith
          · have hlt : B.eval 0 * cm < 0 := lt_of_le_of_ne (not_lt.mp h) (mul_ne_zero hB0 hGw_ne)
            linarith
        -- Choose N large enough that 1 / (N + 1) < δ
        obtain ⟨N, hN⟩ := exists_nat_gt (δ⁻¹)
        let r : ℕ → ℝ := fun n => (((n + N + 1 : ℕ) : ℝ))⁻¹
        have hr_pos : ∀ n, 0 < r n := fun n => inv_pos.mpr (by positivity)
        have hr_tend : Filter.Tendsto r Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun n : ℕ => ((n + N + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
            simpa [Nat.cast_add] using
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
          exact tendsto_inv_atTop_zero.comp h1
        have hε_small : ∀ n, |σ * r n ^ m| < δ := by
          intro n
          rw [abs_mul, hσ_abs, one_mul, abs_pow, abs_of_pos (hr_pos n)]
          have hr_lt_1 : r n ≤ 1 := by
            dsimp only [r]
            exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n + N + 1))
          have hrm_le : r n ^ m ≤ r n := by
            have h1 : r n ^ m = r n * r n ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            rw [h1]
            exact mul_le_of_le_one_right (hr_pos n).le (pow_le_one₀ (hr_pos n).le hr_lt_1)
          have hr_lt_δ : r n < δ := by
            dsimp only [r]
            rw [inv_lt_comm₀ (by positivity) hδ_pos]
            have : (N : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N < n + N + 1)
            linarith
          linarith
        -- Define Qseq n(z) := (r n)^(-m) * (F + C(σ * (r n)^m * B(0)))(w + r n * z)
        let Qseq : ℕ → Polynomial ℝ := fun n =>
          Polynomial.C ((r n ^ m)⁻¹) *
            (F + Polynomial.C (σ * r n ^ m * B.eval 0)).comp
              (Polynomial.C w + Polynomial.C (r n) * Polynomial.X)
        have hQseq_deg : ∀ n, (Qseq n).natDegree ≤ D := by
          intro n
          calc (Qseq n).natDegree
              ≤ ((F + Polynomial.C (σ * r n ^ m * B.eval 0)).comp
                  (Polynomial.C w + Polynomial.C (r n) * Polynomial.X)).natDegree :=
                Polynomial.natDegree_C_mul_le _ _
            _ ≤ (F + Polynomial.C (σ * r n ^ m * B.eval 0)).natDegree *
                  (Polynomial.C w + Polynomial.C (r n) * Polynomial.X).natDegree :=
                Polynomial.natDegree_comp_le
            _ ≤ D * 1 := by
              apply Nat.mul_le_mul
              · calc (F + Polynomial.C _).natDegree
                    ≤ max F.natDegree (Polynomial.C _).natDegree := Polynomial.natDegree_add_le _ _
                  _ ≤ D := by rw [Polynomial.natDegree_C, hFdeg]; exact max_le le_rfl (Nat.zero_le D)
              · rw [add_comm, natDegree_C_mul_X_add_C (hr_pos n).ne' w]
            _ = D := mul_one D
        have hQseq_R : ∀ n, IsRealRooted (Qseq n) := by
          intro n
          obtain ⟨hAε_deg, hAε_R, hAε_pos⟩ := hpert (σ * r n ^ m) (hε_small n)
          have hFε_R : IsRealRooted (F + Polynomial.C (σ * r n ^ m * B.eval 0)) := by
            rw [← szegoComp_add_C_left]
            exact bls_szego_realRooted (le_of_eq hAε_deg) (le_of_eq hBdeg) hAε_R hBR
              (Or.inr fun x hx => (hAε_pos x hx).le)
          -- Composition with C w + C (r n) * X preserves Splits
          have hcomp_R : IsRealRooted ((F + Polynomial.C (σ * r n ^ m * B.eval 0)).comp
              (Polynomial.C w + Polynomial.C (r n) * Polynomial.X)) := by
            have hlin : Polynomial.C w + Polynomial.C (r n) * Polynomial.X =
                Polynomial.C (r n) * Polynomial.X + Polynomial.C w := by ring
            rw [hlin]
            have hfac : ∀ p : Polynomial ℝ, p.Splits →
                (p.comp (Polynomial.C (r n) * Polynomial.X + Polynomial.C w)).Splits := by
              intro p hp
              by_cases hp0 : p = 0
              · subst hp0; simp [Polynomial.Splits.zero]
              · rw [hp.eq_prod_roots, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.multiset_prod_comp]
                apply Polynomial.Splits.C_mul
                apply Polynomial.Splits.multisetProd
                intro f hf
                rw [Multiset.mem_map] at hf
                obtain ⟨g, hg, rfl⟩ := hf
                rw [Multiset.mem_map] at hg
                obtain ⟨a, _, rfl⟩ := hg
                simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
                have hrew : Polynomial.C (r n) * Polynomial.X + Polynomial.C w - Polynomial.C a =
                    Polynomial.C (r n) * (Polynomial.X - Polynomial.C ((a - w) / r n)) := by
                  rw [mul_sub, ← map_mul, mul_div_cancel₀ _ (hr_pos n).ne', map_sub]; ring
                rw [hrew]
                exact Polynomial.Splits.C_mul (Polynomial.Splits.X_sub_C _) _
            exact hfac _ hFε_R
          exact Polynomial.Splits.C_mul hcomp_R _
        have hQseq_simp : ∀ n, Qseq n =
            Polynomial.X ^ m * G.comp (Polynomial.C w + Polynomial.C (r n) * Polynomial.X) +
            Polynomial.C (σ * B.eval 0) := by
          intro n
          dsimp only [Qseq]
          rw [Polynomial.add_comp, Polynomial.C_comp, mul_add, ← map_mul]
          have hconst : (r n ^ m)⁻¹ * (σ * r n ^ m * B.eval 0) = σ * B.eval 0 := by
            have hne : r n ^ m ≠ 0 := pow_ne_zero m (hr_pos n).ne'
            field_simp [hne]
          rw [hconst]
          congr 1
          rw [hFG, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
              Polynomial.X_comp, Polynomial.C_comp]
          have hsub : Polynomial.C w + Polynomial.C (r n) * Polynomial.X - Polynomial.C w =
              Polynomial.C (r n) * Polynomial.X := by ring
          rw [hsub, mul_pow, ← map_pow, ← mul_assoc, ← mul_assoc, ← map_mul,
              inv_mul_cancel₀ (pow_ne_zero m (hr_pos n).ne'), map_one, one_mul]
        have hQtend : ∀ k : ℕ, Filter.Tendsto (fun n => (Qseq n).coeff k) Filter.atTop
            (nhds ((Polynomial.C cm * Polynomial.X ^ m + Polynomial.C (σ * B.eval 0)).coeff k)) := by
          -- First show G.comp(C w + C(r n) * X) converges coeff-wise to C(G.eval w) = C cm
          have hG_tend : ∀ j : ℕ, Filter.Tendsto
              (fun n => (G.comp (Polynomial.C w + Polynomial.C (r n) * Polynomial.X)).coeff j)
              Filter.atTop (nhds ((Polynomial.C cm).coeff j)) := by
            intro j
            have hGcoeff : ∀ ε : ℝ, (G.comp (Polynomial.C w + Polynomial.C ε * Polynomial.X)).coeff j =
                ε ^ j * ((G.comp (Polynomial.X + Polynomial.C w)).coeff j) := by
              intro ε
              have hcomp_eq : G.comp (Polynomial.C w + Polynomial.C ε * Polynomial.X) =
                  (G.comp (Polynomial.X + Polynomial.C w)).comp (Polynomial.C ε * Polynomial.X) := by
                rw [Polynomial.comp_assoc]; simp [add_comm]
              rw [hcomp_eq, coeff_comp_C_mul_X]
              ring
            simp_rw [hGcoeff]
            cases j with
            | zero =>
              simp only [pow_zero, one_mul, Polynomial.coeff_zero_eq_eval_zero,
                Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
              exact tendsto_const_nhds
            | succ j =>
              rw [Polynomial.coeff_C_succ]
              have h0 : (0 : ℝ) ^ (j + 1) * (G.comp (Polynomial.X + Polynomial.C w)).coeff (j + 1) = 0 := by
                rw [zero_pow (by omega), zero_mul]
              rw [← h0]
              exact (hr_tend.pow (j + 1)).mul tendsto_const_nhds
          intro k
          simp_rw [hQseq_simp, Polynomial.coeff_add]
          apply Filter.Tendsto.add _ tendsto_const_nhds
          by_cases hkm : m ≤ k
          · simp_rw [Polynomial.coeff_X_pow_mul', ite_eq_left hkm]
            have hc : (Polynomial.C cm * Polynomial.X ^ m).coeff k = (Polynomial.C cm).coeff (k - m) := by
              rw [mul_comm, Polynomial.coeff_X_pow_mul', ite_eq_left hkm]
            rw [hc]
            exact hG_tend (k - m)
          · simp_rw [Polynomial.coeff_X_pow_mul', ite_eq_right hkm]
            have hc : (Polynomial.C cm * Polynomial.X ^ m).coeff k = 0 := by
              rw [mul_comm, Polynomial.coeff_X_pow_mul', ite_eq_right hkm]
            rw [hc]
            exact tendsto_const_nhds
        have hlim_R := bls_isRealRooted_of_tendsto hQseq_deg hQseq_R hQtend
        exact not_isRealRooted_binomial hm2 hGw_ne (mul_ne_zero (by dsimp only [σ]; split_ifs <;> norm_num) hB0)
          hσ_pos hlim_R

end BLS082


