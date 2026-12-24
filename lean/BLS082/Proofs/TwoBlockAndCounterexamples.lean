/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BLS082.Defs.Hyperbolic
public import BLS082.Proofs.ElementaryAndSzego
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Block Krawtchouk–Descartes–Euler–Rolle Theorem and Counterexamples (Lane B)

Proofs of Theorem 1.2 (2-block Krawtchouk–Descartes–Euler–Rolle root containment),
Theorem 1.5 (explicit rational SOS disproof of Conjecture 2.2 backward implication), and the
non-extendability obstruction core for Theorem 1.4.
-/

public section

namespace BLS082

open Topology

/-! ### Section 1: Private Polynomial, Rolle, Descartes, and Limit Helpers -/

private lemma tb_mem_polyLe_iff {m : ℕ} {f : Polynomial ℝ} :
    f ∈ polyLe m ↔ f.natDegree ≤ m := by
  rw [polyLe, Polynomial.mem_degreeLT]
  by_cases hf : f = 0
  · subst hf; simp
  · rw [Polynomial.degree_eq_natDegree hf]
    exact_mod_cast Nat.lt_succ_iff

private lemma tb_mem_polyZeroSum_iff {m : ℕ} {f : Polynomial ℝ} :
    f ∈ polyZeroSum m ↔ f.natDegree ≤ m ∧ f.coeff (m - 1) = 0 := by
  simp only [polyZeroSum, Submodule.mem_inf, LinearMap.mem_ker, Polynomial.lcoeff_apply]
  exact and_congr_left (fun _ => tb_mem_polyLe_iff)

private lemma tb_coeff_TgOp (n d : ℕ) (g h : Polynomial ℝ) (r : ℕ) :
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
      · rw [ite_eq_right h1, ite_eq_left ⟨hr, h1⟩, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Nat.sub_sub_self hr, ite_eq_left rfl, mul_one]
    · intro k hk hne
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      split_ifs with hk1
      · simp
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
    · intro hnot
      exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  · rw [ite_eq_right (fun h => hr h.1)]
    apply Finset.sum_eq_zero
    intro k hk
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    split_ifs with hk1
    · simp
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

private lemma tb_coeff_coeffRev (m : ℕ) (f : Polynomial ℝ) (k : ℕ) :
    (coeffRev m f).coeff k = if k ≤ m then f.coeff (m - k) else 0 := by
  unfold coeffRev
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ m
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

private lemma tb_eval_coeffRev {m : ℕ} {f : Polynomial ℝ} (hf : f.natDegree ≤ m) {x : ℝ} (hx : x ≠ 0) :
    (coeffRev m f).eval x = x ^ m * f.eval x⁻¹ := by
  unfold coeffRev
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k => x ^ m * (f.coeff k * (x⁻¹) ^ k)) (m + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : m + 1 - 1 - k = m - k := by omega
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hsub]
  have hpow : x ^ m * (x⁻¹) ^ (m - k) = x ^ k := by
    have hm : x ^ m = x ^ k * x ^ (m - k) := by rw [← pow_add, Nat.add_sub_cancel' hkm]
    rw [hm, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
  linear_combination f.coeff (m - k) * hpow.symm

private lemma tb_coeff_comp_C_mul_X (p : Polynomial ℝ) (c : ℝ) (k : ℕ) :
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
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  · have hz : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hz, zero_mul]
    apply Finset.sum_eq_zero
    intro i hi
    have hik : i ≠ k := by have := Finset.mem_range.mp hi; omega
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hik.symm, mul_zero]

private lemma tb_isRealRooted_comp_C_mul_X {p : Polynomial ℝ} (hp : IsRealRooted p) {c : ℝ} (hc : c ≠ 0) :
    IsRealRooted (p.comp (Polynomial.C c * Polynomial.X)) := by
  by_cases hp0 : p = 0
  · subst hp0; simp [IsRealRooted, Polynomial.Splits.zero]
  · rw [hp.eq_prod_roots, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.multiset_prod_comp]
    apply Polynomial.Splits.C_mul
    apply Polynomial.Splits.multisetProd
    intro f hf
    rw [Multiset.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    rw [Multiset.mem_map] at hg
    obtain ⟨a, _, rfl⟩ := hg
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hrew : Polynomial.C c * Polynomial.X - Polynomial.C a =
        Polynomial.C c * (Polynomial.X - Polynomial.C (a / c)) := by
      rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hc]
    rw [hrew]
    exact Polynomial.Splits.C_mul (Polynomial.Splits.X_sub_C _) _

private lemma tb_isRealRooted_of_mul_right {p q : Polynomial ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : IsRealRooted (p * q)) : IsRealRooted q := by
  have h1 := Polynomial.splits_iff_card_roots.mp h
  rw [Polynomial.roots_mul (mul_ne_zero hp hq), Multiset.card_add,
      Polynomial.natDegree_mul hp hq] at h1
  have hp_le := Polynomial.card_roots' p
  have hq_le := Polynomial.card_roots' q
  rw [IsRealRooted, Polynomial.splits_iff_card_roots]
  omega

private lemma tb_rolle_between {p : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (ha : p.eval a = 0) (hb : p.eval b = 0) :
    ∃ c : ℝ, a < c ∧ c < b ∧ p.derivative.eval c = 0 := by
  obtain ⟨c, ⟨hac, hcb⟩, hc⟩ :=
    exists_deriv_eq_zero hab p.continuous.continuousOn (by rw [ha, hb])
  exact ⟨c, hac, hcb, by rwa [Polynomial.deriv] at hc⟩

private lemma tb_rootMultiplicity_derivative_ge {p : Polynomial ℝ} (hp : p ≠ 0) (r : ℝ) :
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

private lemma tb_card_roots_filter_pos_eq_sum (p : Polynomial ℝ) :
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

private lemma tb_natDegree_derivative_real {p : Polynomial ℝ} (hp : 1 ≤ p.natDegree) :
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

private lemma tb_derivative_ne_zero_of_natDegree_pos {p : Polynomial ℝ} (hp : 1 ≤ p.natDegree) :
    p.derivative ≠ 0 := by
  intro h0
  have hne : p ≠ 0 := fun h => by subst h; simp at hp
  have hc := congrArg (fun f : Polynomial ℝ => f.coeff (p.natDegree - 1)) h0
  rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hp] at hc
  have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hnat : ((p.natDegree - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  exact mul_ne_zero hlc hnat hc

private lemma tb_rolle_count_on_finset {p : Polynomial ℝ} (hp : 1 ≤ p.natDegree)
    (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ p.roots) (_hS_nonempty : S.Nonempty) :
    ∃ C : Finset ℝ,
      Disjoint S C ∧
      C.card = S.card - 1 ∧
      (∀ c ∈ C, c ∈ p.derivative.roots) ∧
      (∀ c ∈ C, ∃ a ∈ S, ∃ b ∈ S, a < c ∧ c < b) := by
  classical
  have hder_ne : p.derivative ≠ 0 := tb_derivative_ne_zero_of_natDegree_pos hp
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
    Classical.choose (tb_rolle_between hlt ha hb)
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
    exact Classical.choose_spec (tb_rolle_between hlt ha hb)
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

private noncomputable def tbSignChangesList : List ℝ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a * b < 0 then 1 else 0) + tbSignChangesList (b :: t)

private noncomputable def tbPolySignChanges (p : Polynomial ℝ) : ℕ :=
  tbSignChangesList (((List.range (p.natDegree + 1)).map (fun k => p.coeff k)).filter (· ≠ 0))

private lemma tbSignChangesList_cons_le (a : ℝ) (l : List ℝ) :
    tbSignChangesList l ≤ tbSignChangesList (a :: l) := by
  cases l with
  | nil => simp [tbSignChangesList]
  | cons b t => simp only [tbSignChangesList]; omega

private lemma tbSignChangesList_pos_scale : ∀ (l : List ℝ) (w : List ℝ),
    l.length = w.length → (∀ x ∈ w, 0 < x) →
    tbSignChangesList (List.zipWith (· * ·) l w) = tbSignChangesList l
  | [], [], _, _ => rfl
  | [_], [_], _, _ => rfl
  | a :: b :: t, u :: v :: s, hlen, hpos => by
    have hu : 0 < u := hpos u (by simp)
    have hv : 0 < v := hpos v (by simp)
    have hlen' : (b :: t).length = (v :: s).length := by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen ⊢
      exact hlen
    have ih := tbSignChangesList_pos_scale (b :: t) (v :: s) hlen'
      (fun x hx => hpos x (List.mem_cons_of_mem u hx))
    simp only [List.zipWith_cons_cons, tbSignChangesList] at ih ⊢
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

private lemma tb_polySignChanges_eq_of_ge (p : Polynomial ℝ) {N : ℕ} (hN : p.natDegree ≤ N) :
    tbPolySignChanges p =
      tbSignChangesList (((List.range (N + 1)).map (fun k => p.coeff k)).filter (· ≠ 0)) := by
  unfold tbPolySignChanges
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

private lemma tb_filter_map_deriv_eq_zip (q : Polynomial ℝ) (hq : 1 ≤ q.natDegree) :
    let tail := (((List.range q.natDegree).map (fun k => q.coeff (k + 1))).filter (· ≠ 0))
    let derL := (((List.range (q.derivative.natDegree + 1)).map (fun k => q.derivative.coeff k)).filter (· ≠ 0))
    tbSignChangesList derL = tbSignChangesList tail := by
  intro tail derL
  have hdeg : q.derivative.natDegree + 1 = q.natDegree := by
    rw [tb_natDegree_derivative_real hq]; omega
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
  exact tbSignChangesList_pos_scale _ _ (by simp) hw_pos

private lemma tb_polySignChanges_X_mul (q : Polynomial ℝ) :
    tbPolySignChanges (Polynomial.X * q) = tbPolySignChanges q := by
  by_cases hq : q = 0
  · subst hq; simp [tbPolySignChanges]
  · have hdeg : (Polynomial.X * q).natDegree = q.natDegree + 1 := by
      rw [Polynomial.natDegree_X_mul hq]
    unfold tbPolySignChanges
    rw [hdeg, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Polynomial.coeff_X_mul_zero, List.filter_cons, ne_eq, not_true_eq_false,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    congr 1; congr 1
    refine List.map_congr_left fun k _ => ?_
    simp [Polynomial.coeff_X_mul]

private lemma tb_exists_small_pos_shift {q : Polynomial ℝ} {k : ℕ} (hk : 1 ≤ k)
    (h0 : ∀ j, 1 ≤ j → j < k → q.coeff j = 0) (hck : q.coeff k ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ 0 < q.coeff k * (q.eval δ - q.eval 0) := by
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

private lemma tb_descartes_pos_roots {p : Polynomial ℝ} (hp : p ≠ 0) :
    (p.roots.filter (fun x : ℝ => 0 < x)).card ≤ tbPolySignChanges p := by
  classical
  suffices ∀ n : ℕ, ∀ p : Polynomial ℝ, p.natDegree ≤ n → p ≠ 0 →
      (p.roots.filter (fun x : ℝ => 0 < x)).card ≤ tbPolySignChanges p from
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
      · have hroot0 : p.IsRoot 0 := by rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero]; exact h0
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
        rw [hroots_eq, hq, tb_polySignChanges_X_mul]
        exact ih q hqdeg hqne
      · have hp_pos_deg : 1 ≤ p.natDegree := by omega
        have hder_ne : p.derivative ≠ 0 := tb_derivative_ne_zero_of_natDegree_pos hp_pos_deg
        have hder_deg : p.derivative.natDegree ≤ n := by
          rw [tb_natDegree_derivative_real hp_pos_deg, hdeg_eq]; omega
        have ih_der := ih p.derivative hder_deg hder_ne
        let S := p.roots.toFinset.filter (fun x : ℝ => 0 < x)
        by_cases hSempty : S = ∅
        · rw [tb_card_roots_filter_pos_eq_sum]
          have : p.roots.toFinset.filter (fun x : ℝ => 0 < x) = ∅ := hSempty
          rw [this, Finset.sum_empty]; exact Nat.zero_le _
        · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
          obtain ⟨C, hdisj, hCcard, hCmem, hCbet⟩ :=
            tb_rolle_count_on_finset hp_pos_deg S (fun x hx => Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1) hS_ne
          have hCpos : ∀ c ∈ C, 0 < c := by
            intro c hc
            obtain ⟨a, haS, _, _, hac, _⟩ := hCbet c hc
            have ha : 0 < a := (Finset.mem_filter.mp haS).2
            linarith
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
              have hm := tb_rootMultiplicity_derivative_ge hpne x
              have h0' : p.derivative.rootMultiplicity x = 0 := by
                by_contra hne
                apply hnot
                exact (Polynomial.mem_roots hder_ne).mpr
                  ((Polynomial.rootMultiplicity_pos hder_ne).mp (Nat.pos_of_ne_zero hne))
              omega
            rw [hsplit, hz, add_zero]
            exact Finset.sum_le_sum fun x _ => tb_rootMultiplicity_derivative_ge hpne x
          have hsum2 : C.card ≤ ∑ x ∈ C, p.derivative.rootMultiplicity x := by
            calc C.card = ∑ _x ∈ C, 1 := by simp
              _ ≤ ∑ x ∈ C, p.derivative.rootMultiplicity x := Finset.sum_le_sum fun x hx =>
                  (Polynomial.rootMultiplicity_pos hder_ne).mpr ((Polynomial.mem_roots hder_ne).mp (hCmem x hx))
          have hsum_S : ∑ x ∈ S, (p.rootMultiplicity x - 1) + S.card =
              (p.roots.filter (fun x : ℝ => 0 < x)).card := by
            rw [tb_card_roots_filter_pos_eq_sum]
            have h1 : ∑ x ∈ S, (p.rootMultiplicity x - 1) + ∑ _x ∈ S, 1 = ∑ x ∈ S, p.rootMultiplicity x := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x hx => ?_
              have hpos : 1 ≤ p.rootMultiplicity x :=
                (Polynomial.rootMultiplicity_pos hpne).mpr
                  ((Polynomial.mem_roots hpne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1))
              omega
            simpa [S] using h1
          have hSpos : 1 ≤ S.card := Finset.Nonempty.card_pos hS_ne
          let tail := (((List.range p.natDegree).map (fun k => p.coeff (k + 1))).filter (· ≠ 0))
          have hsc_p : tbPolySignChanges p = tbSignChangesList (p.coeff 0 :: tail) := by
            unfold tbPolySignChanges
            rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.filter_cons,
                ite_eq_left (by simpa using h0)]
            rfl
          have hsc_der : tbPolySignChanges p.derivative = tbSignChangesList tail := by
            unfold tbPolySignChanges
            exact tb_filter_map_deriv_eq_zip p hp_pos_deg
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
          · have hdrop : tbPolySignChanges p = tbPolySignChanges p.derivative + 1 := by
              rw [hsc_p, hsc_der, htail_eq, tbSignChangesList, ite_eq_left hsign]; omega
            have htot := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => p.derivative.rootMultiplicity x)
              hsub (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_union hdisj', ← tb_card_roots_filter_pos_eq_sum] at htot
            omega
          · have hpos_prod : 0 < p.coeff 0 * p.coeff k :=
              lt_of_le_of_ne (not_lt.mp hsign) (Ne.symm (mul_ne_zero h0 hk_spec.2))
            let r_min := S.min' hS_ne
            have hr_min_mem : r_min ∈ S := Finset.min'_mem S hS_ne
            have hr_min_pos : 0 < r_min := (Finset.mem_filter.mp hr_min_mem).2
            have hr_min_root : p.eval r_min = 0 :=
              (Polynomial.mem_roots hpne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr_min_mem).1)
            obtain ⟨δ, hδ_pos, hδ_lt, hδ_shift⟩ :=
              tb_exists_small_pos_shift hk_spec.1 hk_min hk_spec.2 hr_min_pos
            have hδ'_ex : ∃ δ' ∈ Set.Icc δ r_min, p.eval δ' = p.eval 0 := by
              have hval0 : p.eval 0 = p.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero p).symm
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
            rw [Finset.sum_insert hc0_not_un, Finset.sum_union hdisj', ← tb_card_roots_filter_pos_eq_sum] at htot
            have hc0_mult : 1 ≤ p.derivative.rootMultiplicity c0 :=
              (Polynomial.rootMultiplicity_pos hder_ne).mpr hc0_root
            have hsc_le : tbPolySignChanges p.derivative ≤ tbPolySignChanges p := by
              rw [hsc_p, hsc_der]; exact tbSignChangesList_cons_le _ _
            omega

private lemma tb_isRealRooted_of_tendsto {d : ℕ} {Pseq : ℕ → Polynomial ℝ} {P : Polynomial ℝ}
    (hdeg : ∀ n, (Pseq n).natDegree ≤ d)
    (hR : ∀ n, IsRealRooted (Pseq n))
    (htend : ∀ k, Filter.Tendsto (fun n => (Pseq n).coeff k) Filter.atTop (nhds (P.coeff k))) :
    IsRealRooted P := by
  by_cases hP0 : P = 0
  · subst hP0; exact Polynomial.Splits.zero
  · have hrep : ∀ n : ℕ, ∃ (s : ℝ) (v : Fin d → ℝ × ℝ),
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

/-! ### Section 2: Proof of Theorem 1.5 (Disproof of Conjecture 2.2 Backward Implication) -/

private noncomputable def eTildeQ (n k : ℕ) : MvPolynomial (Fin n) ℚ :=
  MvPolynomial.C ((Nat.choose n k : ℚ)⁻¹) * MvPolynomial.esymm (Fin n) ℚ k

private noncomputable def sQ (n : ℕ) : MvPolynomial (Fin n) ℚ :=
  (eTildeQ n 1) ^ 2 - eTildeQ n 2

private lemma map_esymm_rat (n k : ℕ) :
    MvPolynomial.map (Rat.castHom ℝ) (MvPolynomial.esymm (Fin n) ℚ k) =
      MvPolynomial.esymm (Fin n) ℝ k := by
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.map_X]

private lemma map_eTildeQ (n k : ℕ) :
    MvPolynomial.map (Rat.castHom ℝ) (eTildeQ n k) = eTilde n k := by
  simp [eTildeQ, eTilde, map_esymm_rat]

private lemma map_sQ (n : ℕ) :
    MvPolynomial.map (Rat.castHom ℝ) (sQ n) = (eTilde n 1) ^ 2 - eTilde n 2 := by
  simp [sQ, map_eTildeQ]

private lemma esymm2_mul_two_rat (n : ℕ) :
    (2 : MvPolynomial (Fin n) ℚ) * MvPolynomial.esymm (Fin n) ℚ 2 =
      (∑ i : Fin n, MvPolynomial.X i) ^ 2 - ∑ i : Fin n, (MvPolynomial.X i) ^ 2 := by
  classical
  have hoff : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      (MvPolynomial.X p.1 * MvPolynomial.X p.2 : MvPolynomial (Fin n) ℚ) =
      (2 : MvPolynomial (Fin n) ℚ) * MvPolynomial.esymm (Fin n) ℚ 2 := by
    rw [MvPolynomial.esymm, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin n)).powersetCard 2)
      (fun p hp => by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_offDiag.mp hp).2.2⟩)]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
    have hfib : (Finset.univ : Finset (Fin n)).offDiag.filter
        (fun p => ({p.1, p.2} : Finset (Fin n)) = {a, b}) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hxy, hset⟩
        have hx : x ∈ ({a, b} : Finset (Fin n)) := hset ▸ Finset.mem_insert_self x {y}
        have hy : y ∈ ({a, b} : Finset (Fin n)) :=
          hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · subst hx hy; exact ⟨hab, rfl⟩
        · subst hx hy; exact ⟨hab.symm, Finset.pair_comm _ _⟩
    rw [hfib, Finset.sum_pair (by intro h; exact hab (Prod.mk.inj h).1),
        Finset.prod_pair hab]
    ring
  have hsq : (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℚ)) ^ 2 =
      (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, MvPolynomial.X p.1 * MvPolynomial.X p.2) +
      ∑ i : Fin n, (MvPolynomial.X i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    have hsplit : (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) =
        (Finset.univ : Finset (Fin n)).offDiag ∪ (Finset.univ : Finset (Fin n)).diag := by
      ext ⟨i, j⟩
      simp only [Finset.mem_product, Finset.mem_univ, and_self, Finset.mem_union,
        Finset.mem_offDiag, Finset.mem_diag, true_and, true_iff]
      exact ne_or_eq i j
    have hdisj : Disjoint (Finset.univ : Finset (Fin n)).offDiag (Finset.univ : Finset (Fin n)).diag := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_offDiag.mp hp1).2.2 (Finset.mem_diag.mp hp2).2
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    rw [Finset.sum_diag]
    refine Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [← hoff, hsq]
  ring

private lemma sQ_eq_sum_sq_diff {n : ℕ} (hn : 2 ≤ n) :
    sQ n = MvPolynomial.C (1 / (2 * (n : ℚ) ^ 2 * ((n : ℚ) - 1))) *
      ∑ p : Fin n × Fin n, (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin n) ℚ) ^ 2 := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hsum_diff : ∑ p : Fin n × Fin n,
      (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin n) ℚ) ^ 2 =
      MvPolynomial.C (2 * (n : ℚ)) * ∑ i : Fin n, (MvPolynomial.X i) ^ 2 -
      MvPolynomial.C 2 * (∑ i : Fin n, MvPolynomial.X i) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hexp : ∀ i j : Fin n,
        (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) ℚ) ^ 2 =
        (MvPolynomial.X i) ^ 2 - (2 : MvPolynomial (Fin n) ℚ) * (MvPolynomial.X i * MvPolynomial.X j) +
          (MvPolynomial.X j) ^ 2 := fun i j => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    simp only [map_mul, map_ofNat, map_natCast, sq]
    ring
  have hsq_sum : ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℚ) ^ 2 =
      (∑ i : Fin n, MvPolynomial.X i) ^ 2 -
      (2 : MvPolynomial (Fin n) ℚ) * MvPolynomial.esymm (Fin n) ℚ 2 := by
    have h := esymm2_mul_two_rat n
    linear_combination h
  have hch1 : (Nat.choose n 1 : ℚ) = (n : ℚ) := by simp
  have hch2 : (Nat.choose n 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    have hcast : ((n * (n - 1) / 2 : ℕ) : ℚ) * 2 = ((n * (n - 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel heven
    have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [Nat.cast_mul, hsub] at hcast
    linarith
  rw [hsum_diff, hsq_sum]
  unfold sQ eTildeQ
  rw [MvPolynomial.esymm_one, hch1, hch2, mul_pow, ← map_pow]
  have hc1 : (1 / (2 * (n : ℚ) ^ 2 * ((n : ℚ) - 1))) * (2 * (n : ℚ) - 2) = ((n : ℚ)⁻¹) ^ 2 := by
    field_simp [hn0, hn1]
  have hc2 : (1 / (2 * (n : ℚ) ^ 2 * ((n : ℚ) - 1))) * (4 * (n : ℚ)) =
      ((n : ℚ) * ((n : ℚ) - 1) / 2)⁻¹ := by
    field_simp [hn0, hn1]; norm_num
  have hrew : MvPolynomial.C (1 / (2 * (n : ℚ) ^ 2 * ((n : ℚ) - 1))) *
      (MvPolynomial.C (2 * (n : ℚ)) * ((∑ i : Fin n, MvPolynomial.X i) ^ 2 -
        (2 : MvPolynomial (Fin n) ℚ) * MvPolynomial.esymm (Fin n) ℚ 2) -
        MvPolynomial.C 2 * (∑ i : Fin n, MvPolynomial.X i) ^ 2) =
      MvPolynomial.C ((1 / (2 * (n : ℚ) ^ 2 * ((n : ℚ) - 1))) * (2 * (n : ℚ) - 2)) *
        (∑ i : Fin n, MvPolynomial.X i) ^ 2 -
      MvPolynomial.C ((1 / (2 * (n : ℚ) ^ 2 * ((n : ℚ) - 1))) * (4 * (n : ℚ))) *
        MvPolynomial.esymm (Fin n) ℚ 2 := by
    simp only [map_mul, map_sub, map_ofNat]
    ring
  rw [hrew, hc1, hc2]

private lemma sR_eq_sum_sq_diff {n : ℕ} (hn : 2 ≤ n) :
    (eTilde n 1) ^ 2 - eTilde n 2 =
      MvPolynomial.C (1 / (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1))) *
        ∑ p : Fin n × Fin n, (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin n) ℝ) ^ 2 := by
  have h := congrArg (MvPolynomial.map (Rat.castHom ℝ)) (sQ_eq_sum_sq_diff hn)
  rw [map_sQ] at h
  simpa only [map_mul, map_sum, map_pow, map_sub, MvPolynomial.map_C, MvPolynomial.map_X,
    map_div₀, map_one, map_ofNat, map_natCast] using h

private lemma dirDerivOne_add {n : ℕ} (f g : MvPolynomial (Fin n) ℝ) :
    dirDerivOne (f + g) = dirDerivOne f + dirDerivOne g := by
  simp only [dirDerivOne, map_add, Finset.sum_add_distrib]

private lemma dirDerivOne_sub {n : ℕ} (f g : MvPolynomial (Fin n) ℝ) :
    dirDerivOne (f - g) = dirDerivOne f - dirDerivOne g := by
  simp only [dirDerivOne, map_sub, Finset.sum_sub_distrib]

private lemma dirDerivOne_C {n : ℕ} (c : ℝ) :
    dirDerivOne (MvPolynomial.C c : MvPolynomial (Fin n) ℝ) = 0 := by
  simp only [dirDerivOne, MvPolynomial.pderiv_C, Finset.sum_const_zero]

private lemma dirDerivOne_mul {n : ℕ} (f g : MvPolynomial (Fin n) ℝ) :
    dirDerivOne (f * g) = dirDerivOne f * g + f * dirDerivOne g := by
  simp only [dirDerivOne, MvPolynomial.pderiv_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]

private lemma dirDerivOne_C_mul {n : ℕ} (c : ℝ) (f : MvPolynomial (Fin n) ℝ) :
    dirDerivOne (MvPolynomial.C c * f) = MvPolynomial.C c * dirDerivOne f := by
  rw [dirDerivOne_mul, dirDerivOne_C, zero_mul, zero_add]

private lemma dirDerivOne_pow {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    dirDerivOne (f ^ k) = MvPolynomial.C (k : ℝ) * f ^ (k - 1) * dirDerivOne f := by
  induction k with
  | zero =>
    rw [pow_zero, ← map_one MvPolynomial.C, dirDerivOne_C]
    simp
  | succ k ih =>
    rw [pow_succ, dirDerivOne_mul, ih]
    cases k with
    | zero => simp
    | succ k' =>
      have hp : f ^ k' * f = f ^ (k' + 1) := (pow_succ f k').symm
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
      linear_combination (MvPolynomial.C (k' + 1 : ℝ) * dirDerivOne f) * hp

private lemma dirDerivOne_X {n : ℕ} (i : Fin n) :
    dirDerivOne (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) = 1 := by
  classical
  unfold dirDerivOne
  rw [Finset.sum_eq_single i]
  · exact MvPolynomial.pderiv_X_self i
  · intro j _ hji; exact MvPolynomial.pderiv_X_of_ne hji.symm
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma dirDerivOne_eTilde1 {n : ℕ} (hn : 1 ≤ n) :
    dirDerivOne (eTilde n 1) = 1 := by
  unfold eTilde
  rw [MvPolynomial.esymm_one, Nat.choose_one_right, dirDerivOne_C_mul]
  have hsum : dirDerivOne (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)) =
      MvPolynomial.C (n : ℝ) := by
    unfold dirDerivOne
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin n, ∑ j : Fin n, MvPolynomial.pderiv j (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) = 1 :=
      fun i => dirDerivOne_X i
    simp_rw [h1]
    simp
  rw [hsum, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), map_one]

private lemma dirDerivOne_sR {n : ℕ} (hn : 2 ≤ n) :
    dirDerivOne ((eTilde n 1) ^ 2 - eTilde n 2) = 0 := by
  rw [sR_eq_sum_sq_diff hn, dirDerivOne_C_mul]
  suffices h : dirDerivOne (∑ p : Fin n × Fin n,
      (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin n) ℝ) ^ 2) = 0 by
    rw [h, mul_zero]
  unfold dirDerivOne
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p _
  change dirDerivOne ((MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin n) ℝ) ^ 2) = 0
  rw [dirDerivOne_pow, dirDerivOne_sub, dirDerivOne_X, dirDerivOne_X, sub_self, mul_zero]

/-- Theorem 1.5: Disproof of the backward implication of Conjecture 2.2 for all `d ≥ 3, n ≥ 2`. -/
theorem proof_thm_1_5_conj22_disproof
    {n d : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n) :
    IsHookShaped n d (pConj22 n d) ∧
    MvPolynomial.eval (fun _ => 1) (pConj22 n d) = 1 ∧
    ¬ IsHyperbolic (pConj22 n d) (fun _ => 1) ∧
    IsRationalSOS (mixedDerivOne (pConj22 n d)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set t : MvPolynomial (Fin n) ℝ := eTilde n 1
  set s : MvPolynomial (Fin n) ℝ := t ^ 2 - eTilde n 2
  have hp_eq : pConj22 n d = t ^ d + s * t ^ (d - 2) := by
    unfold pConj22
    have hpow : t ^ (d - 2) * t ^ 2 = t ^ d := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    dsimp only [t, s]
    rw [map_ofNat]
    linear_combination -hpow
  have ht1 : MvPolynomial.eval (fun _ => 1) t = 1 := by
    dsimp only [t, eTilde]
    rw [MvPolynomial.esymm_one, Nat.choose_one_right, map_mul, MvPolynomial.eval_C, map_sum]
    simp [inv_mul_cancel₀ hn0]
  have hs1 : MvPolynomial.eval (fun _ => 1) s = 0 := by
    dsimp only [s, t]
    rw [sR_eq_sum_sq_diff hn, map_mul, map_sum]
    have hz : ∑ p : Fin n × Fin n,
        MvPolynomial.eval (fun _ => 1) ((MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin n) ℝ) ^ 2) = 0 :=
      Finset.sum_eq_zero fun p _ => by simp
    rw [hz, mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. IsHookShaped
    refine ⟨fun i => if i = 1 then 2 else if i = 2 then -1 else 0, ?_⟩
    unfold hookPoly pConj22
    have h2le : 2 ≤ min n d := le_min hn (by omega)
    have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 (min n d) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hmem2 : (2 : ℕ) ∈ Finset.Icc 1 (min n d) := Finset.mem_Icc.mpr ⟨by omega, h2le⟩
    have hsum : ∑ i ∈ Finset.Icc 1 (min n d),
        MvPolynomial.C (if i = 1 then (2 : ℝ) else if i = 2 then -1 else 0) *
          (eTilde n 1) ^ (d - i) * eTilde n i =
        MvPolynomial.C (2 : ℝ) * (eTilde n 1) ^ (d - 1) * eTilde n 1 +
        MvPolynomial.C (-1 : ℝ) * (eTilde n 1) ^ (d - 2) * eTilde n 2 := by
      have hsplit : Finset.Icc 1 (min n d) = {1, 2} ∪ (Finset.Icc 1 (min n d) \ {1, 2}) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
        constructor
        · intro hx; by_cases h : x = 1 ∨ x = 2
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
        · rintro ((rfl | rfl) | ⟨hx, _⟩)
          · exact hmem1
          · exact hmem2
          · exact hx
      rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
      have hrest : ∑ i ∈ Finset.Icc 1 (min n d) \ {1, 2},
          MvPolynomial.C (if i = 1 then (2 : ℝ) else if i = 2 then -1 else 0) *
            (eTilde n 1) ^ (d - i) * eTilde n i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [hi.2.1, hi.2.2]
      rw [hrest, add_zero, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)]
      simp
    rw [hsum]
    have hpow : (eTilde n 1) ^ (d - 1) * eTilde n 1 = (eTilde n 1) ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [mul_assoc, hpow, map_neg, map_one]
    ring
  · -- 2. eval 1 (pConj22 n d) = 1
    rw [hp_eq, map_add, map_pow, map_mul, map_pow, ht1, hs1]
    simp
  · -- 3. ¬ IsHyperbolic (pConj22 n d) 1
    rintro ⟨_, hhyp⟩
    let y : Fin n → ℝ := fun i => if i.val = 0 then (n : ℝ) - 1 else -1
    have hR := hhyp y
    have hslice_t : slicePoly t y (fun _ => 1) = Polynomial.X := by
      unfold slicePoly
      dsimp only [t, eTilde]
      rw [MvPolynomial.esymm_one, Nat.choose_one_right, map_mul, MvPolynomial.aeval_C, map_sum]
      simp only [MvPolynomial.aeval_X, map_one, one_mul, Polynomial.algebraMap_eq]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hysum : ∑ i : Fin n, Polynomial.C (y i) = 0 := by
        rw [← map_sum]
        have hy0 : ∑ i : Fin n, y i = 0 := by
          let i0 : Fin n := ⟨0, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          have h1 : y i0 = (n : ℝ) - 1 := by simp [y, i0]
          have h2 : ∑ i ∈ Finset.univ.erase i0, y i = -((n : ℝ) - 1) := by
            have hconst : ∀ i ∈ Finset.univ.erase i0, y i = -1 := fun i hi => by
              have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
              have hval : i.val ≠ 0 := fun hv => hne (Fin.ext hv)
              simp [y, hval]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
            ring
          rw [h1, h2]; ring
        rw [hy0, map_zero]
      rw [hysum, zero_add, ← Polynomial.C_eq_natCast, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ hn0, map_one, one_mul]
    have hslice_s : slicePoly s y (fun _ => 1) = Polynomial.C (MvPolynomial.eval y s) := by
      unfold slicePoly
      dsimp only [s, t]
      rw [sR_eq_sum_sq_diff hn, map_mul, MvPolynomial.aeval_C, map_sum,
          map_mul, MvPolynomial.eval_C, map_sum, map_mul]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [map_pow, map_sub, MvPolynomial.aeval_X, MvPolynomial.eval_X, map_one, one_mul]
      ring_nf
    have hsy_pos : 0 < MvPolynomial.eval y s := by
      dsimp only [s, t]
      rw [sR_eq_sum_sq_diff hn, map_mul, MvPolynomial.eval_C, map_sum]
      have hc_pos : 0 < 1 / (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hn1' : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have hn0' : (0 : ℝ) < (n : ℝ) := by linarith
        positivity
      apply mul_pos hc_pos
      let p0 : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
      have hterm_pos : 0 < MvPolynomial.eval y
          ((MvPolynomial.X p0.1 - MvPolynomial.X p0.2 : MvPolynomial (Fin n) ℝ) ^ 2) := by
        simp only [map_pow, map_sub, MvPolynomial.eval_X, p0, y]
        have hdiff : ((n : ℝ) - 1) - (-1) = (n : ℝ) := by ring
        simp only [↓reduceIte, Nat.one_ne_zero, hdiff]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        positivity
      have hnn : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
          0 ≤ MvPolynomial.eval y ((MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin n) ℝ) ^ 2) := by
        intro p _; simp only [map_pow, map_sub, MvPolynomial.eval_X]; exact sq_nonneg _
      exact Finset.sum_pos' hnn ⟨p0, Finset.mem_univ p0, hterm_pos⟩
    have hslice_p : slicePoly (pConj22 n d) y (fun _ => 1) =
        Polynomial.X ^ (d - 2) * (Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.eval y s)) := by
      rw [hp_eq]
      unfold slicePoly at hslice_t hslice_s ⊢
      rw [map_add, map_pow, map_mul, map_pow, hslice_t, hslice_s]
      have hpow : Polynomial.X ^ (d - 2) * Polynomial.X ^ 2 = (Polynomial.X : Polynomial ℝ) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      linear_combination -hpow
    rw [hslice_p] at hR
    set q : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.eval y s)
    have hq_deg : q.natDegree = 2 := by
      dsimp only [q]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · simp
    have hq_ne : q ≠ 0 := fun h => by rw [h] at hq_deg; simp at hq_deg
    have hq_R : IsRealRooted q :=
      tb_isRealRooted_of_mul_right (pow_ne_zero (d - 2) Polynomial.X_ne_zero) hq_ne hR
    have hq_card : q.roots.card = 2 := (Polynomial.splits_iff_card_roots.mp hq_R).trans hq_deg
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < q.roots.card)
    have hev : q.eval x = 0 := (Polynomial.mem_roots hq_ne).mp hx
    simp only [q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hev
    nlinarith [sq_nonneg x, hsy_pos]
  · -- 4. IsRationalSOS (mixedDerivOne (pConj22 n d))
    have hdt : dirDerivOne t = 1 := dirDerivOne_eTilde1 (by omega)
    have hds : dirDerivOne s = 0 := dirDerivOne_sR hn
    have hd1 : dirDerivOne (pConj22 n d) =
        MvPolynomial.C (d : ℝ) * t ^ (d - 1) + MvPolynomial.C ((d : ℝ) - 2) * s * t ^ (d - 3) := by
      rw [hp_eq, dirDerivOne_add, dirDerivOne_pow, hdt, mul_one,
          dirDerivOne_mul, hds, zero_mul, zero_add, dirDerivOne_pow, hdt, mul_one]
      have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
      have hsub : d - 2 - 1 = d - 3 := by omega
      rw [hcast, hsub]
      ring
    have hmix : mixedDerivOne (pConj22 n d) =
        MvPolynomial.C (d : ℝ) * (t ^ (d - 1)) ^ 2 +
        MvPolynomial.C ((d : ℝ) - 2) * (s * t ^ (d - 3)) ^ 2 +
        MvPolynomial.C (2 * (d : ℝ) - 6) * s * (t ^ (d - 2)) ^ 2 := by
      unfold mixedDerivOne
      by_cases hd3 : d = 3
      · subst hd3
        have hd2 : dirDerivOne (dirDerivOne (pConj22 n 3)) = MvPolynomial.C (6 : ℝ) * t := by
          rw [hd1, dirDerivOne_add, dirDerivOne_C_mul, dirDerivOne_pow, hdt, mul_one]
          simp only [Nat.reduceSub, pow_zero, mul_one, dirDerivOne_C_mul, hds, mul_zero, add_zero,
            pow_one, ← mul_assoc, ← map_mul]
          norm_num
        rw [hd2, hd1, hp_eq]
        simp only [Nat.reduceSub, pow_zero, pow_one, mul_one, Nat.cast_ofNat]
        have hc1 : (3 : ℝ) - 2 = 1 := by norm_num
        have hc2 : 2 * (3 : ℝ) - 6 = 0 := by norm_num
        rw [hc1, hc2]
        simp only [map_one, map_zero, map_ofNat]
        ring
      · have hd4 : 4 ≤ d := by omega
        have hd2 : dirDerivOne (dirDerivOne (pConj22 n d)) =
            MvPolynomial.C ((d : ℝ) * ((d : ℝ) - 1)) * t ^ (d - 2) +
            MvPolynomial.C (((d : ℝ) - 2) * ((d : ℝ) - 3)) * s * t ^ (d - 4) := by
          rw [hd1, dirDerivOne_add, dirDerivOne_C_mul, dirDerivOne_pow, hdt, mul_one,
              mul_assoc (MvPolynomial.C ((d : ℝ) - 2)), dirDerivOne_C_mul,
              dirDerivOne_mul, hds, zero_mul, zero_add, dirDerivOne_pow, hdt, mul_one]
          have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          have h2 : ((d - 3 : ℕ) : ℝ) = (d : ℝ) - 3 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
          have hs1' : d - 1 - 1 = d - 2 := by omega
          have hs2' : d - 3 - 1 = d - 4 := by omega
          rw [h1, h2, hs1', hs2']
          simp only [map_mul]
          ring
        rw [hd2, hd1, hp_eq]
        have hp_dd : t ^ (d - 1) * t ^ (d - 1) = (t ^ (d - 1)) ^ 2 := (sq _).symm
        have hp_d2 : t ^ d * t ^ (d - 2) = (t ^ (d - 1)) ^ 2 := by
          rw [sq, ← pow_add, ← pow_add]; congr 1; omega
        have hp_13 : t ^ (d - 1) * t ^ (d - 3) = (t ^ (d - 2)) ^ 2 := by
          rw [sq, ← pow_add, ← pow_add]; congr 1; omega
        have hp_d4 : t ^ d * t ^ (d - 4) = (t ^ (d - 2)) ^ 2 := by
          rw [sq, ← pow_add, ← pow_add]; congr 1; omega
        have hp_22 : t ^ (d - 2) * t ^ (d - 2) = (t ^ (d - 2)) ^ 2 := (sq _).symm
        have hp_24 : t ^ (d - 2) * t ^ (d - 4) = (t ^ (d - 3)) ^ 2 := by
          rw [sq, ← pow_add, ← pow_add]; congr 1; omega
        have hp_33 : t ^ (d - 3) * t ^ (d - 3) = (t ^ (d - 3)) ^ 2 := (sq _).symm
        simp only [map_mul, map_sub, map_ofNat, map_one]
        linear_combination
          -(MvPolynomial.C (d : ℝ) * (MvPolynomial.C (d : ℝ) - 1)) * hp_d2
          + (2 * MvPolynomial.C (d : ℝ) * (MvPolynomial.C (d : ℝ) - 2) * s) * hp_13
          - (MvPolynomial.C (d : ℝ) - 2) * (MvPolynomial.C (d : ℝ) - 3) * s * hp_d4
          - MvPolynomial.C (d : ℝ) * (MvPolynomial.C (d : ℝ) - 1) * s * hp_22
          - (MvPolynomial.C (d : ℝ) - 2) * (MvPolynomial.C (d : ℝ) - 3) * s ^ 2 * hp_24
          + (MvPolynomial.C (d : ℝ) - 2) ^ 2 * s ^ 2 * hp_33
    -- Express as explicit Fin (2 + n * n) rational SOS
    let cPair : ℚ := (2 * (d : ℚ) - 6) / (2 * (n : ℚ) ^ 2 * ((n : ℚ) - 1))
    let ePair : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
    let c : Fin (2 + n * n) → ℚ := fun j =>
      if j.val = 0 then (d : ℚ)
      else if j.val = 1 then (d : ℚ) - 2
      else cPair
    let q : Fin (2 + n * n) → MvPolynomial (Fin n) ℚ := fun j =>
      if h0 : j.val = 0 then (eTildeQ n 1) ^ (d - 1)
      else if h1 : j.val = 1 then sQ n * (eTildeQ n 1) ^ (d - 3)
      else
        let idx : Fin (n * n) := ⟨j.val - 2, by omega⟩
        let p := ePair.symm idx
        (MvPolynomial.X p.1 - MvPolynomial.X p.2) * (eTildeQ n 1) ^ (d - 2)
    refine ⟨2 + n * n, c, q, ?_, ?_⟩
    · intro j
      dsimp only [c, cPair]
      split_ifs
      · positivity
      · have hd' : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
        linarith
      · have hd' : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
        have hn' : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
        have hden : (0 : ℚ) < 2 * (n : ℚ) ^ 2 * ((n : ℚ) - 1) := by
          have : (0 : ℚ) < (n : ℚ) - 1 := by linarith
          positivity
        exact div_nonneg (by linarith) hden.le
    · rw [hmix]
      rw [Fin.sum_univ_add (a := 2) (b := n * n)]
      have hfirst : ∑ i : Fin 2, MvPolynomial.C (c (Fin.castAdd (n * n) i) : ℝ) *
          (MvPolynomial.map (Rat.castHom ℝ) (q (Fin.castAdd (n * n) i))) ^ 2 =
          MvPolynomial.C (d : ℝ) * (t ^ (d - 1)) ^ 2 +
          MvPolynomial.C ((d : ℝ) - 2) * (s * t ^ (d - 3)) ^ 2 := by
        rw [Fin.sum_univ_two]
        dsimp only [c, q]
        simp only [Fin.val_castAdd, Fin.val_zero, Fin.val_one, ↓reduceIte, ↓reduceDIte,
          Nat.one_ne_zero, Rat.cast_natCast, Rat.cast_sub, Rat.cast_ofNat,
          map_pow, map_mul, map_eTildeQ, map_sQ]
        rfl
      have hsecond : ∑ i : Fin (n * n), MvPolynomial.C (c (Fin.natAdd 2 i) : ℝ) *
          (MvPolynomial.map (Rat.castHom ℝ) (q (Fin.natAdd 2 i))) ^ 2 =
          MvPolynomial.C (2 * (d : ℝ) - 6) * s * (t ^ (d - 2)) ^ 2 := by
        have hterm : ∀ i : Fin (n * n),
            MvPolynomial.C (c (Fin.natAdd 2 i) : ℝ) *
              (MvPolynomial.map (Rat.castHom ℝ) (q (Fin.natAdd 2 i))) ^ 2 =
            MvPolynomial.C (cPair : ℝ) *
              ((MvPolynomial.X (ePair.symm i).1 - MvPolynomial.X (ePair.symm i).2 : MvPolynomial (Fin n) ℝ) ^ 2) *
              (t ^ (d - 2)) ^ 2 := by
          intro i
          have hv0 : (Fin.natAdd 2 i).val ≠ 0 := by simp
          have hv1 : (Fin.natAdd 2 i).val ≠ 1 := by simp; omega
          have hidx : (⟨(Fin.natAdd 2 i).val - 2, by omega⟩ : Fin (n * n)) = i := by
            ext; simp
          dsimp only [c, q]
          simp only [hv0, hv1, ↓reduceIte, ↓reduceDIte, hidx, map_mul, map_sub, map_pow,
            MvPolynomial.map_X, map_eTildeQ]
          dsimp only [t]
          ring
        simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [Fintype.sum_equiv ePair.symm _
          (fun p : Fin n × Fin n => (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin n) ℝ) ^ 2)
          (fun _ => rfl)]
        dsimp only [s, t]
        rw [sR_eq_sum_sq_diff hn, ← mul_assoc, ← map_mul]
        congr 2; congr 1
        dsimp only [cPair]
        push_cast
        ring
      rw [hfirst, hsecond]

/-! ### Section 3: Proof of Theorem 1.4 Core (Non-Extendability for `d ≥ 5`) -/

private lemma gNonExt_expand (d : ℕ) :
    gNonExt d = Polynomial.X ^ (d - 5) *
      (Polynomial.X ^ 5 - Polynomial.C 23 * Polynomial.X ^ 3 +
       Polynomial.C 66 * Polynomial.X ^ 2 - Polynomial.C 68 * Polynomial.X + Polynomial.C 24) := by
  unfold gNonExt
  simp only [map_ofNat]
  ring

private lemma gNonExt_coeff (d : ℕ) (hd : 5 ≤ d) :
    (gNonExt d).coeff d = 1 ∧
    (gNonExt d).coeff (d - 1) = 0 ∧
    (gNonExt d).coeff (d - 2) = -23 ∧
    (gNonExt d).coeff (d - 3) = 66 ∧
    (gNonExt d).coeff (d - 4) = -68 ∧
    (gNonExt d).coeff (d - 5) = 24 ∧
    (∀ k, k < d - 5 → (gNonExt d).coeff k = 0) ∧
    (∀ k, d < k → (gNonExt d).coeff k = 0) := by
  set P5 : Polynomial ℝ := Polynomial.X ^ 5 - Polynomial.C 23 * Polynomial.X ^ 3 +
    Polynomial.C 66 * Polynomial.X ^ 2 - Polynomial.C 68 * Polynomial.X + Polynomial.C 24
  have hP5 : ∀ j : ℕ, P5.coeff j =
      if j = 5 then 1 else if j = 3 then -23 else if j = 2 then 66
      else if j = 1 then -68 else if j = 0 then 24 else 0 := by
    intro j
    dsimp only [P5]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases j with _ | _ | _ | _ | _ | _ | j <;> norm_num
  have hmul : ∀ m : ℕ, (gNonExt d).coeff m = if d - 5 ≤ m then P5.coeff (m - (d - 5)) else 0 := by
    intro m
    rw [gNonExt_expand, Polynomial.coeff_X_pow_mul']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul, ite_eq_left (by omega : d - 5 ≤ d), (by omega : d - (d - 5) = 5), hP5]; norm_num
  · rw [hmul, ite_eq_left (by omega : d - 5 ≤ d - 1), (by omega : d - 1 - (d - 5) = 4), hP5]; norm_num
  · rw [hmul, ite_eq_left (by omega : d - 5 ≤ d - 2), (by omega : d - 2 - (d - 5) = 3), hP5]; norm_num
  · rw [hmul, ite_eq_left (by omega : d - 5 ≤ d - 3), (by omega : d - 3 - (d - 5) = 2), hP5]; norm_num
  · rw [hmul, ite_eq_left (by omega : d - 5 ≤ d - 4), (by omega : d - 4 - (d - 5) = 1), hP5]; norm_num
  · rw [hmul, ite_eq_left le_rfl, Nat.sub_self, hP5]; norm_num
  · intro k hk; rw [hmul, ite_eq_right (by omega)]
  · intro k hk
    rw [hmul, ite_eq_left (by omega : d - 5 ≤ k), hP5]
    have hgt : 5 < k - (d - 5) := by omega
    split_ifs <;> first | omega | rfl

private lemma coeff_X_sub_C_pow (r : ℝ) (d k : ℕ) :
    ((Polynomial.X - Polynomial.C r) ^ d).coeff k =
      if k ≤ d then (Nat.choose d k : ℝ) * (-r) ^ (d - k) else 0 := by
  have hrew : Polynomial.X - Polynomial.C r = Polynomial.X + Polynomial.C (-r) := by
    rw [map_neg, sub_eq_add_neg]
  rw [hrew, add_pow, Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ d
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · rw [← map_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ k),
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one, mul_comm]
    · intro j _ hne
      rw [← map_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ j),
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne.symm, mul_zero]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← map_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ j),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega : k ≠ j), mul_zero]

private lemma not_isRealRooted_fc (c : ℝ) :
    ¬ IsRealRooted (Polynomial.X ^ 5 + Polynomial.C c * Polynomial.X ^ 4 +
      Polynomial.C 23 * Polynomial.X ^ 3 - Polynomial.C 33 * Polynomial.X ^ 2 +
      Polynomial.C (68 / 3 : ℝ) * Polynomial.X - Polynomial.C 6) := by
  classical
  set fc : Polynomial ℝ := Polynomial.X ^ 5 + Polynomial.C c * Polynomial.X ^ 4 +
    Polynomial.C 23 * Polynomial.X ^ 3 - Polynomial.C 33 * Polynomial.X ^ 2 +
    Polynomial.C (68 / 3 : ℝ) * Polynomial.X - Polynomial.C 6
  have hdeg : fc.natDegree = 5 := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      dsimp only [fc]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      have h0 : k ≠ 0 := by omega
      have h1 : 1 ≠ k := by omega
      have h2 : k ≠ 2 := by omega
      have h3 : k ≠ 3 := by omega
      have h4 : k ≠ 4 := by omega
      have h5 : k ≠ 5 := by omega
      simp [h0, h1, h2, h3, h4, h5]
    · apply Polynomial.le_natDegree_of_ne_zero
      dsimp only [fc]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
  have hne : fc ≠ 0 := fun h => by rw [h] at hdeg; simp at hdeg
  intro hR
  by_cases hc1 : c = -23 / 3
  · have hfac : fc = (Polynomial.X - 1) ^ 3 *
        (Polynomial.X ^ 2 - Polynomial.C (14 / 3 : ℝ) * Polynomial.X + Polynomial.C 6) := by
      dsimp only [fc]; rw [hc1]
      have h3 : (Polynomial.C (3 : ℝ)) ≠ 0 := by simp
      apply mul_left_cancel₀ h3
      have h14 : Polynomial.C (3 : ℝ) * Polynomial.C (14 / 3 : ℝ) = Polynomial.C 14 := by rw [← map_mul]; norm_num
      have h23 : Polynomial.C (3 : ℝ) * Polynomial.C (-23 / 3 : ℝ) = Polynomial.C (-23) := by rw [← map_mul]; norm_num
      have h68 : Polynomial.C (3 : ℝ) * Polynomial.C (68 / 3 : ℝ) = Polynomial.C 68 := by rw [← map_mul]; norm_num
      have hL : Polynomial.C (3 : ℝ) * (Polynomial.X ^ 5 + Polynomial.C (-23 / 3 : ℝ) * Polynomial.X ^ 4 +
          Polynomial.C 23 * Polynomial.X ^ 3 - Polynomial.C 33 * Polynomial.X ^ 2 +
          Polynomial.C (68 / 3 : ℝ) * Polynomial.X - Polynomial.C 6) =
          Polynomial.C 3 * Polynomial.X ^ 5 + (Polynomial.C 3 * Polynomial.C (-23 / 3 : ℝ)) * Polynomial.X ^ 4 +
          Polynomial.C 3 * Polynomial.C 23 * Polynomial.X ^ 3 - Polynomial.C 3 * Polynomial.C 33 * Polynomial.X ^ 2 +
          (Polynomial.C 3 * Polynomial.C (68 / 3 : ℝ)) * Polynomial.X - Polynomial.C 3 * Polynomial.C 6 := by ring
      have hR' : Polynomial.C (3 : ℝ) * ((Polynomial.X - 1) ^ 3 *
          (Polynomial.X ^ 2 - Polynomial.C (14 / 3 : ℝ) * Polynomial.X + Polynomial.C 6)) =
          (Polynomial.X - 1) ^ 3 *
            (Polynomial.C 3 * Polynomial.X ^ 2 - (Polynomial.C 3 * Polynomial.C (14 / 3 : ℝ)) * Polynomial.X +
              Polynomial.C 3 * Polynomial.C 6) := by ring
      rw [hL, hR', h14, h23, h68]
      simp only [map_neg, map_ofNat]
      norm_num
      ring
    set q : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.C (14 / 3 : ℝ) * Polynomial.X + Polynomial.C 6
    have hq_deg : q.natDegree = 2 := by
      dsimp only [q]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
      · have hle : (Polynomial.X ^ 2 - Polynomial.C (14 / 3 : ℝ) * Polynomial.X).natDegree = 2 := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
        rw [hle]; simp
    have hq_ne : q ≠ 0 := fun h => by rw [h] at hq_deg; simp at hq_deg
    have hq_R : IsRealRooted q :=
      tb_isRealRooted_of_mul_right (pow_ne_zero 3 (Polynomial.X_sub_C_ne_zero 1)) hq_ne (hfac ▸ hR)
    have hcard : q.roots.card = 2 := (Polynomial.splits_iff_card_roots.mp hq_R).trans hq_deg
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < q.roots.card)
    have hev : q.eval x = 0 := (Polynomial.mem_roots hq_ne).mp hx
    simp only [q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hev
    nlinarith [sq_nonneg (x - 7 / 3)]
  · by_cases hc2 : c = -185 / 24
    · have hfac : fc = (Polynomial.X - Polynomial.C 2) ^ 3 *
          (Polynomial.X ^ 2 - Polynomial.C (41 / 24 : ℝ) * Polynomial.X + Polynomial.C (3 / 4 : ℝ)) := by
        dsimp only [fc]; rw [hc2]
        have heq : Polynomial.X ^ 5 + Polynomial.C (-185 / 24 : ℝ) * Polynomial.X ^ 4 +
            Polynomial.C 23 * Polynomial.X ^ 3 - Polynomial.C 33 * Polynomial.X ^ 2 +
            Polynomial.C (68 / 3 : ℝ) * Polynomial.X - Polynomial.C 6 -
            (Polynomial.X - Polynomial.C 2) ^ 3 *
              (Polynomial.X ^ 2 - Polynomial.C (41 / 24 : ℝ) * Polynomial.X + Polynomial.C (3 / 4 : ℝ)) = 0 := by
          have h24 : (Polynomial.C (24 : ℝ)) ≠ 0 := by simp
          apply mul_left_cancel₀ h24
          rw [mul_zero]
          have ha : Polynomial.C (24 : ℝ) * Polynomial.C (-185 / 24 : ℝ) = Polynomial.C (-185) := by rw [← map_mul]; norm_num
          have hb : Polynomial.C (24 : ℝ) * Polynomial.C (68 / 3 : ℝ) = Polynomial.C 544 := by rw [← map_mul]; norm_num
          have hc' : Polynomial.C (24 : ℝ) * Polynomial.C (41 / 24 : ℝ) = Polynomial.C 41 := by rw [← map_mul]; norm_num
          have hd' : Polynomial.C (24 : ℝ) * Polynomial.C (3 / 4 : ℝ) = Polynomial.C 18 := by rw [← map_mul]; norm_num
          have hmul : Polynomial.C (24 : ℝ) * (Polynomial.X ^ 5 + Polynomial.C (-185 / 24 : ℝ) * Polynomial.X ^ 4 +
              Polynomial.C 23 * Polynomial.X ^ 3 - Polynomial.C 33 * Polynomial.X ^ 2 +
              Polynomial.C (68 / 3 : ℝ) * Polynomial.X - Polynomial.C 6 -
              (Polynomial.X - Polynomial.C 2) ^ 3 *
                (Polynomial.X ^ 2 - Polynomial.C (41 / 24 : ℝ) * Polynomial.X + Polynomial.C (3 / 4 : ℝ))) =
              Polynomial.C 24 * Polynomial.X ^ 5 + (Polynomial.C 24 * Polynomial.C (-185 / 24 : ℝ)) * Polynomial.X ^ 4 +
              Polynomial.C 24 * Polynomial.C 23 * Polynomial.X ^ 3 - Polynomial.C 24 * Polynomial.C 33 * Polynomial.X ^ 2 +
              (Polynomial.C 24 * Polynomial.C (68 / 3 : ℝ)) * Polynomial.X - Polynomial.C 24 * Polynomial.C 6 -
              (Polynomial.X - Polynomial.C 2) ^ 3 *
                (Polynomial.C 24 * Polynomial.X ^ 2 - (Polynomial.C 24 * Polynomial.C (41 / 24 : ℝ)) * Polynomial.X +
                  (Polynomial.C 24 * Polynomial.C (3 / 4 : ℝ))) := by ring
          rw [hmul, ha, hb, hc', hd']
          simp only [map_neg, map_ofNat]
          norm_num
          ring
        exact sub_eq_zero.mp heq
      set q : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.C (41 / 24 : ℝ) * Polynomial.X + Polynomial.C (3 / 4 : ℝ)
      have hq_deg : q.natDegree = 2 := by
        dsimp only [q]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
        · have hle : (Polynomial.X ^ 2 - Polynomial.C (41 / 24 : ℝ) * Polynomial.X).natDegree = 2 := by
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
          rw [hle]; simp
      have hq_ne : q ≠ 0 := fun h => by rw [h] at hq_deg; simp at hq_deg
      have hq_R : IsRealRooted q :=
        tb_isRealRooted_of_mul_right (pow_ne_zero 3 (Polynomial.X_sub_C_ne_zero 2)) hq_ne (hfac ▸ hR)
      have hcard : q.roots.card = 2 := (Polynomial.splits_iff_card_roots.mp hq_R).trans hq_deg
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < q.roots.card)
      have hev : q.eval x = 0 := (Polynomial.mem_roots hq_ne).mp hx
      simp only [q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hev
      nlinarith [sq_nonneg (x - 41 / 48)]
    · -- General case: c ∉ {-23/3, -185/24}
      let F : ℝ → ℝ := fun v => v⁻¹ + c + 23 * v - 33 * v ^ 2 + (68 / 3 : ℝ) * v ^ 3 - 6 * v ^ 4
      have hF_deriv : ∀ v : ℝ, v ≠ 0 →
          HasDerivAt F (-(1 + 6 * v) * (1 - v) ^ 2 * (1 - 2 * v) ^ 2 / v ^ 2) v := by
        intro v hv
        have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(v ^ 2)⁻¹) v := hasDerivAt_inv hv
        have h2 : HasDerivAt (fun _ : ℝ => c) 0 v := hasDerivAt_const v c
        have h3 : HasDerivAt (fun x : ℝ => 23 * x) 23 v := by
          simpa using (hasDerivAt_id v).const_mul (23 : ℝ)
        have h4 : HasDerivAt (fun x : ℝ => 33 * x ^ 2) (66 * v) v := by
          have := (hasDerivAt_pow 2 v).const_mul (33 : ℝ)
          convert this using 1; ring
        have h5 : HasDerivAt (fun x : ℝ => (68 / 3 : ℝ) * x ^ 3) (68 * v ^ 2) v := by
          have := (hasDerivAt_pow 3 v).const_mul (68 / 3 : ℝ)
          convert this using 1; ring
        have h6 : HasDerivAt (fun x : ℝ => 6 * x ^ 4) (24 * v ^ 3) v := by
          have := (hasDerivAt_pow 4 v).const_mul (6 : ℝ)
          convert this using 1; ring
        have hall := ((((h1.add h2).add h3).sub h4).add h5).sub h6
        convert hall using 1
        field_simp [hv]
        ring
      have hF_anti_pos : StrictAntiOn F (Set.Ioi 0) := by
        have h1 : StrictAntiOn F (Set.Ioc 0 (1 / 2)) := by
          apply strictAntiOn_of_deriv_neg (convex_Ioc 0 (1 / 2))
          · intro v hv
            exact (hF_deriv v hv.1.ne').continuousAt.continuousWithinAt
          · intro v hv
            rw [interior_Ioc] at hv
            rw [(hF_deriv v hv.1.ne').deriv]
            have hnum : 0 < (1 + 6 * v) * (1 - v) ^ 2 * (1 - 2 * v) ^ 2 := by
              have h1' : 0 < 1 + 6 * v := by linarith [hv.1]
              have h2' : 0 < (1 - v) ^ 2 := sq_pos_of_pos (by linarith [hv.2])
              have h3' : 0 < (1 - 2 * v) ^ 2 := sq_pos_of_pos (by linarith [hv.2])
              positivity
            have hden : 0 < v ^ 2 := sq_pos_of_pos hv.1
            have : -(1 + 6 * v) * (1 - v) ^ 2 * (1 - 2 * v) ^ 2 / v ^ 2 =
                -((1 + 6 * v) * (1 - v) ^ 2 * (1 - 2 * v) ^ 2 / v ^ 2) := by ring
            rw [this]
            exact neg_neg_of_pos (div_pos hnum hden)
        have h2 : StrictAntiOn F (Set.Icc (1 / 2) 1) := by
          apply strictAntiOn_of_deriv_neg (convex_Icc (1 / 2) 1)
          · intro v hv
            exact (hF_deriv v (by linarith [hv.1])).continuousAt.continuousWithinAt
          · intro v hv
            rw [interior_Icc] at hv
            rw [(hF_deriv v (by linarith [hv.1])).deriv]
            have hnum : 0 < (1 + 6 * v) * (1 - v) ^ 2 * (1 - 2 * v) ^ 2 := by
              have h1' : 0 < 1 + 6 * v := by linarith [hv.1]
              have h2' : 0 < (1 - v) ^ 2 := sq_pos_of_pos (by linarith [hv.2])
              have h3' : 0 < (1 - 2 * v) ^ 2 := sq_pos_of_neg (by linarith [hv.1])
              positivity
            have hden : 0 < v ^ 2 := sq_pos_of_pos (by linarith [hv.1])
            have : -(1 + 6 * v) * (1 - v) ^ 2 * (1 - 2 * v) ^ 2 / v ^ 2 =
                -((1 + 6 * v) * (1 - v) ^ 2 * (1 - 2 * v) ^ 2 / v ^ 2) := by ring
            rw [this]
            exact neg_neg_of_pos (div_pos hnum hden)
        have h3 : StrictAntiOn F (Set.Ici 1) := by
          apply strictAntiOn_of_deriv_neg (convex_Ici 1)
          · intro v hv
            exact (hF_deriv v (by linarith [Set.mem_Ici.mp hv])).continuousAt.continuousWithinAt
          · intro v hv
            rw [interior_Ici] at hv
            rw [(hF_deriv v (by linarith [Set.mem_Ioi.mp hv])).deriv]
            have hv1 : 1 < v := hv
            have hnum : 0 < (1 + 6 * v) * (1 - v) ^ 2 * (1 - 2 * v) ^ 2 := by
              have h1' : 0 < 1 + 6 * v := by linarith
              have h2' : 0 < (1 - v) ^ 2 := sq_pos_of_neg (by linarith)
              have h3' : 0 < (1 - 2 * v) ^ 2 := sq_pos_of_neg (by linarith)
              positivity
            have hden : 0 < v ^ 2 := sq_pos_of_pos (by linarith)
            have : -(1 + 6 * v) * (1 - v) ^ 2 * (1 - 2 * v) ^ 2 / v ^ 2 =
                -((1 + 6 * v) * (1 - v) ^ 2 * (1 - 2 * v) ^ 2 / v ^ 2) := by ring
            rw [this]
            exact neg_neg_of_pos (div_pos hnum hden)
        intro x hx y hy hxy
        have hx0 : 0 < x := hx
        have hy0 : 0 < y := hy
        by_cases hx1 : x ≤ 1 / 2
        · by_cases hy1 : y ≤ 1 / 2
          · exact h1 ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ hxy
          · push Not at hy1
            have hstep1 : F (1 / 2) ≤ F x := by
              rcases lt_or_eq_of_le hx1 with hlt | rfl
              · exact (h1 ⟨hx0, hx1⟩ ⟨by norm_num, le_rfl⟩ hlt).le
              · exact le_rfl
            by_cases hy2 : y ≤ 1
            · exact lt_of_lt_of_le (h2 ⟨le_rfl, by norm_num⟩ ⟨hy1.le, hy2⟩ hy1) hstep1
            · push Not at hy2
              have hstep2 : F 1 < F (1 / 2) := h2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
              have hstep3 : F y < F 1 := h3 le_rfl hy2.le hy2
              linarith
        · push Not at hx1
          by_cases hx2 : x ≤ 1
          · by_cases hy2 : y ≤ 1
            · exact h2 ⟨hx1.le, hx2⟩ ⟨by linarith, hy2⟩ hxy
            · push Not at hy2
              have hstep1 : F 1 ≤ F x := by
                rcases lt_or_eq_of_le hx2 with hlt | rfl
                · exact (h2 ⟨hx1.le, hx2⟩ ⟨by norm_num, le_rfl⟩ hlt).le
                · exact le_rfl
              have hstep2 : F y < F 1 := h3 le_rfl hy2.le hy2
              linarith
          · push Not at hx2
            exact h3 hx2.le (lt_trans hx2 hxy).le hxy
      have hF_mono_neg1 : StrictMonoOn F (Set.Iic (-1 / 6)) := by
        apply strictMonoOn_of_deriv_pos (convex_Iic (-1 / 6))
        · intro v hv
          exact (hF_deriv v (by linarith [Set.mem_Iic.mp hv])).continuousAt.continuousWithinAt
        · intro v hv
          rw [interior_Iic] at hv
          rw [(hF_deriv v (by linarith [Set.mem_Iio.mp hv])).deriv]
          have hv1 : v < -1 / 6 := hv
          have hnum : 0 < -(1 + 6 * v) * (1 - v) ^ 2 * (1 - 2 * v) ^ 2 := by
            have h1' : 0 < -(1 + 6 * v) := by linarith
            have h2' : 0 < (1 - v) ^ 2 := sq_pos_of_pos (by linarith)
            have h3' : 0 < (1 - 2 * v) ^ 2 := sq_pos_of_pos (by linarith)
            positivity
          exact div_pos hnum (sq_pos_of_neg (by linarith))
      have hF_anti_neg2 : StrictAntiOn F (Set.Ico (-1 / 6) 0) := by
        apply strictAntiOn_of_deriv_neg (convex_Ico (-1 / 6) 0)
        · intro v hv
          exact (hF_deriv v hv.2.ne).continuousAt.continuousWithinAt
        · intro v hv
          rw [interior_Ico] at hv
          rw [(hF_deriv v hv.2.ne).deriv]
          have hnum : 0 < (1 + 6 * v) * (1 - v) ^ 2 * (1 - 2 * v) ^ 2 := by
            have h1' : 0 < 1 + 6 * v := by linarith [hv.1]
            have h2' : 0 < (1 - v) ^ 2 := sq_pos_of_pos (by linarith [hv.2])
            have h3' : 0 < (1 - 2 * v) ^ 2 := sq_pos_of_pos (by linarith [hv.2])
            positivity
          have hden : 0 < v ^ 2 := sq_pos_of_neg hv.2
          have : -(1 + 6 * v) * (1 - v) ^ 2 * (1 - 2 * v) ^ 2 / v ^ 2 =
              -((1 + 6 * v) * (1 - v) ^ 2 * (1 - 2 * v) ^ 2 / v ^ 2) := by ring
          rw [this]
          exact neg_neg_of_pos (div_pos hnum hden)
      -- Algebraic identities linking fc, fc', fc'', and F
      have hfc_F : ∀ z : ℝ, z ≠ 0 → fc.eval z = z ^ 4 * F z⁻¹ := by
        intro z hz
        dsimp only [fc, F]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        field_simp [hz]
      have hfc_deriv_id : ∀ z : ℝ, z * fc.derivative.eval z - 4 * fc.eval z =
          (z + 6) * (z - 1) ^ 2 * (z - 2) ^ 2 := by
        intro z
        have hder : fc.derivative = Polynomial.C 5 * Polynomial.X ^ 4 +
            Polynomial.C (4 * c) * Polynomial.X ^ 3 + Polynomial.C 69 * Polynomial.X ^ 2 -
            Polynomial.C 66 * Polynomial.X + Polynomial.C (68 / 3 : ℝ) := by
          dsimp only [fc]
          simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
            Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C, mul_one,
            Nat.cast_ofNat, sub_zero]
          simp only [← mul_assoc, ← map_mul]
          norm_num
          ring
        rw [hder]
        dsimp only [fc]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        ring
      have hfc_0 : fc.eval 0 ≠ 0 := by
        dsimp only [fc]; simp
      have hfc_1 : fc.eval 1 ≠ 0 := by
        dsimp only [fc]; simp; intro h; apply hc1; linarith
      have hfc_2 : fc.eval 2 ≠ 0 := by
        dsimp only [fc]; simp; intro h; apply hc2; linarith
      have hsimple : ∀ z : ℝ, fc.eval z = 0 → z ≠ -6 → fc.rootMultiplicity z = 1 := by
        intro z hz hzm6
        have hz0 : z ≠ 0 := fun h => hfc_0 (h ▸ hz)
        have hz1 : z ≠ 1 := fun h => hfc_1 (h ▸ hz)
        have hz2 : z ≠ 2 := fun h => hfc_2 (h ▸ hz)
        have hder_ne : fc.derivative.eval z ≠ 0 := by
          intro h0
          have hid := hfc_deriv_id z
          rw [hz, h0, mul_zero, mul_zero, sub_zero] at hid
          have hz6 : z + 6 ≠ 0 := fun h => hzm6 (by linarith)
          have hpos : (z + 6) * (z - 1) ^ 2 * (z - 2) ^ 2 ≠ 0 :=
            mul_ne_zero (mul_ne_zero hz6 (pow_ne_zero 2 (sub_ne_zero.mpr hz1)))
              (pow_ne_zero 2 (sub_ne_zero.mpr hz2))
          exact hpos hid.symm
        have hge : 1 ≤ fc.rootMultiplicity z := (Polynomial.rootMultiplicity_pos hne).mpr hz
        have hle : fc.rootMultiplicity z ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hdvd : (Polynomial.X - Polynomial.C z) ^ 2 ∣ fc :=
            (Polynomial.le_rootMultiplicity_iff hne).mp (by omega)
          obtain ⟨q, hq⟩ := hdvd
          have hd' := congrArg (Polynomial.eval z) (congrArg Polynomial.derivative hq)
          simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, sub_self] at hd'
          norm_num at hd'
          exact hder_ne hd'
        omega
      have hmult_m6 : fc.rootMultiplicity (-6) ≤ 2 := by
        by_contra hgt; push Not at hgt
        have hz : fc.eval (-6) = 0 :=
          (Polynomial.rootMultiplicity_pos hne).mp (by omega)
        have hdvd : (Polynomial.X - Polynomial.C (-6)) ^ 3 ∣ fc :=
          (Polynomial.le_rootMultiplicity_iff hne).mp (by omega)
        obtain ⟨q, hq⟩ := hdvd
        have hd2 : fc.derivative.derivative.eval (-6) = 0 := by
          have h1 := congrArg Polynomial.derivative (congrArg Polynomial.derivative hq)
          have h2 := congrArg (Polynomial.eval (-6)) h1
          simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
            Polynomial.derivative_add,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, mul_zero, add_zero,
            zero_pow (by omega : 2 ≠ 0), zero_pow (by omega : 3 ≠ 0)] at h2
          norm_num at h2
          exact h2
        have hder2 : fc.derivative.derivative = Polynomial.C 20 * Polynomial.X ^ 3 +
            Polynomial.C (12 * c) * Polynomial.X ^ 2 + Polynomial.C 138 * Polynomial.X -
            Polynomial.C 66 := by
          dsimp only [fc]
          simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
            Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C, mul_one,
            Nat.cast_ofNat, sub_zero, add_zero]
          simp only [← mul_assoc, map_mul]
          norm_num
          simp only [map_ofNat]
          ring
        rw [hder2] at hd2
        dsimp only [fc] at hz
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hz hd2
        linarith
      -- Bound positive roots ≤ 1
      let Spos := fc.roots.toFinset.filter (fun z : ℝ => 0 < z)
      have hSpos_card : Spos.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        have ha_pos : 0 < a := (Finset.mem_filter.mp ha).2
        have hb_pos : 0 < b := (Finset.mem_filter.mp hb).2
        have ha_r : fc.eval a = 0 := (Polynomial.mem_roots hne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
        have hb_r : fc.eval b = 0 := (Polynomial.mem_roots hne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hb).1)
        have hFa : F a⁻¹ = 0 := by
          have := hfc_F a ha_pos.ne'
          rw [ha_r] at this
          exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 4 ha_pos.ne')
        have hFb : F b⁻¹ = 0 := by
          have := hfc_F b hb_pos.ne'
          rw [hb_r] at this
          exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 4 hb_pos.ne')
        have hinv_eq : a⁻¹ = b⁻¹ := hF_anti_pos.injOn (inv_pos.mpr ha_pos) (inv_pos.mpr hb_pos) (hFa.trans hFb.symm)
        exact inv_injective hinv_eq
      have hpos_sum : (fc.roots.filter (fun z : ℝ => 0 < z)).card ≤ 1 := by
        rw [tb_card_roots_filter_pos_eq_sum]
        change (∑ z ∈ Spos, fc.rootMultiplicity z) ≤ 1
        calc ∑ z ∈ Spos, fc.rootMultiplicity z
            = ∑ _z ∈ Spos, 1 := Finset.sum_congr rfl fun z hz =>
                hsimple z ((Polynomial.mem_roots hne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1))
                  (by linarith [(Finset.mem_filter.mp hz).2])
          _ = Spos.card := by simp
          _ ≤ 1 := hSpos_card
      -- Bound negative roots ≤ 2
      let Sneg := fc.roots.toFinset.filter (fun z : ℝ => z < 0)
      have hneg_eq_sum : (fc.roots.filter (fun z : ℝ => z < 0)).card =
          ∑ z ∈ Sneg, fc.rootMultiplicity z := by
        rw [← Multiset.toFinset_sum_count_eq (fc.roots.filter (fun z : ℝ => z < 0))]
        have htf : (fc.roots.filter (fun z : ℝ => z < 0)).toFinset = Sneg := by
          ext z; simp [Sneg]
        rw [htf]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hlt : z < 0 := (Finset.mem_filter.mp hz).2
        rw [Multiset.count_filter_of_pos (p := fun z : ℝ => z < 0) hlt, Polynomial.count_roots fc]
      have hneg_sum : (fc.roots.filter (fun z : ℝ => z < 0)).card ≤ 2 := by
        rw [hneg_eq_sum]
        by_cases hm6 : (-6 : ℝ) ∈ Sneg
        · -- If -6 is a root, F(-1/6) = 0, so -6 is the UNIQUE negative root!
          have hFm6 : F (-1 / 6) = 0 := by
            have hr := (Polynomial.mem_roots hne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hm6).1)
            have := hfc_F (-6) (by norm_num)
            rw [hr] at this
            have hinv : ((-6 : ℝ))⁻¹ = -1 / 6 := by norm_num
            rw [hinv] at this
            exact (mul_eq_zero.mp this.symm).resolve_left (by norm_num)
          have huniq : Sneg = {-6} := by
            ext z
            simp only [Finset.mem_singleton]
            constructor
            · intro hz
              have hz_neg : z < 0 := (Finset.mem_filter.mp hz).2
              have hz_r : fc.eval z = 0 :=
                (Polynomial.mem_roots hne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1)
              have hFz : F z⁻¹ = 0 := by
                have := hfc_F z hz_neg.ne
                rw [hz_r] at this
                exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 4 hz_neg.ne)
              have hinv_eq : z⁻¹ = -1 / 6 := by
                rcases lt_trichotomy z⁻¹ (-1 / 6) with hlt | heq | hgt
                · exfalso
                  have := hF_mono_neg1 hlt.le le_rfl hlt
                  linarith
                · exact heq
                · exfalso
                  have := hF_anti_neg2 ⟨le_rfl, by norm_num⟩ ⟨hgt.le, inv_lt_zero.mpr hz_neg⟩ hgt
                  linarith
              have : z = -6 := by
                have h1 : (z⁻¹)⁻¹ = (-1 / 6 : ℝ)⁻¹ := congrArg Inv.inv hinv_eq
                rw [inv_inv] at h1
                linarith
              exact this
            · rintro rfl; exact hm6
          rw [huniq, Finset.sum_singleton]
          exact hmult_m6
        · -- Otherwise -6 ∉ Sneg, so every negative root is simple and sits in (-∞, -6) or (-6, 0)
          have hsplit : Sneg = Sneg.filter (fun z => z⁻¹ < -1 / 6) ∪ Sneg.filter (fun z => -1 / 6 < z⁻¹) := by
            ext z
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hz
              have hne6 : z ≠ -6 := fun h => hm6 (h ▸ hz)
              have hne_inv : z⁻¹ ≠ -1 / 6 := by
                intro h
                apply hne6
                have h1 : (z⁻¹)⁻¹ = (-1 / 6 : ℝ)⁻¹ := congrArg Inv.inv h
                rw [inv_inv] at h1; linarith
              rcases lt_or_gt_of_ne hne_inv with h | h
              · exact Or.inl ⟨hz, h⟩
              · exact Or.inr ⟨hz, h⟩
            · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
          have hc1' : (Sneg.filter (fun z => z⁻¹ < -1 / 6)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            have ha_mem := (Finset.mem_filter.mp ha).1
            have hb_mem := (Finset.mem_filter.mp hb).1
            have ha_lt := (Finset.mem_filter.mp ha).2
            have hb_lt := (Finset.mem_filter.mp hb).2
            have ha_neg : a < 0 := (Finset.mem_filter.mp ha_mem).2
            have hb_neg : b < 0 := (Finset.mem_filter.mp hb_mem).2
            have hFa : F a⁻¹ = 0 := by
              have hr := (Polynomial.mem_roots hne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp ha_mem).1)
              have := hfc_F a ha_neg.ne; rw [hr] at this
              exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 4 ha_neg.ne)
            have hFb : F b⁻¹ = 0 := by
              have hr := (Polynomial.mem_roots hne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hb_mem).1)
              have := hfc_F b hb_neg.ne; rw [hr] at this
              exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 4 hb_neg.ne)
            exact inv_injective (hF_mono_neg1.injOn ha_lt.le hb_lt.le (hFa.trans hFb.symm))
          have hc2' : (Sneg.filter (fun z => -1 / 6 < z⁻¹)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            have ha_mem := (Finset.mem_filter.mp ha).1
            have hb_mem := (Finset.mem_filter.mp hb).1
            have ha_gt := (Finset.mem_filter.mp ha).2
            have hb_gt := (Finset.mem_filter.mp hb).2
            have ha_neg : a < 0 := (Finset.mem_filter.mp ha_mem).2
            have hb_neg : b < 0 := (Finset.mem_filter.mp hb_mem).2
            have hFa : F a⁻¹ = 0 := by
              have hr := (Polynomial.mem_roots hne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp ha_mem).1)
              have := hfc_F a ha_neg.ne; rw [hr] at this
              exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 4 ha_neg.ne)
            have hFb : F b⁻¹ = 0 := by
              have hr := (Polynomial.mem_roots hne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hb_mem).1)
              have := hfc_F b hb_neg.ne; rw [hr] at this
              exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 4 hb_neg.ne)
            exact inv_injective (hF_anti_neg2.injOn ⟨ha_gt.le, inv_lt_zero.mpr ha_neg⟩
              ⟨hb_gt.le, inv_lt_zero.mpr hb_neg⟩ (hFa.trans hFb.symm))
          have hSneg_card : Sneg.card ≤ 2 := by
            rw [hsplit]
            exact (Finset.card_union_le _ _).trans (by omega)
          calc ∑ z ∈ Sneg, fc.rootMultiplicity z
              = ∑ _z ∈ Sneg, 1 := Finset.sum_congr rfl fun z hz =>
                  hsimple z ((Polynomial.mem_roots hne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1))
                    (fun h => hm6 (h ▸ hz))
            _ = Sneg.card := by simp
            _ ≤ 2 := hSneg_card
      -- Total roots ≤ 3 < 5
      have htot : fc.roots.card = (fc.roots.filter (fun z : ℝ => 0 < z)).card +
          (fc.roots.filter (fun z : ℝ => z < 0)).card := by
        have h1 := Multiset.filter_add_not (fun z : ℝ => 0 < z) fc.roots
        have h2 : fc.roots.filter (fun z : ℝ => ¬ 0 < z) = fc.roots.filter (fun z : ℝ => z < 0) := by
          apply Multiset.filter_congr
          intro z hz
          have hz0 : z ≠ 0 := fun h => by
            have hr : fc.eval z = 0 := (Polynomial.mem_roots hne).mp hz
            rw [h] at hr
            exact hfc_0 hr
          constructor
          · intro h; exact lt_of_le_of_ne (not_lt.mp h) hz0
          · intro h; linarith
        rw [h2] at h1
        have := congrArg Multiset.card h1
        simpa [Multiset.card_add] using this.symm
      have hcard5 : fc.roots.card = 5 := (Polynomial.splits_iff_card_roots.mp hR).trans hdeg
      omega

/-- Core non-extendability obstruction for Theorem 1.4: `g_d ∈ H_{+,0,d}` and `T_{g_d}` admits
no linear hyperbolicity-preserving extension on `ℝ[t]_d` for `d ≥ 5`. -/
theorem proof_thm_1_4_nonext_core
    {d : ℕ} (hd : 5 ≤ d) :
    InHPlus d (gNonExt d) ∧
    ¬ ∃ T' : polyLe d →ₗ[ℝ] polyLe d,
      (∀ f : polyLe d, IsRealRooted f.1 → IsRealRooted (T' f).1) ∧
      (∀ f : polyLe d, f.1 ∈ polyZeroSum d → (T' f).1 = TgOp d d (gNonExt d) f.1) := by
  obtain ⟨hg_d, hg_d1, hg_d2, hg_d3, hg_d4, hg_d5, hg_lt, hg_gt⟩ := gNonExt_coeff d hd
  have hg_deg : (gNonExt d).natDegree = d := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; exact hg_gt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hg_d]; norm_num)
  have hg_mon : (gNonExt d).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg, hg_d]
  constructor
  · -- 1. InHPlus d (gNonExt d)
    refine ⟨tb_mem_polyZeroSum_iff.mpr ⟨le_of_eq hg_deg, hg_d1⟩, hg_mon, hg_deg, ?_⟩
    let r : Fin (d - 1) → ℝ := fun i => if i.val < 2 then 1 else if i.val < 4 then 2 else 0
    refine ⟨r, ?_, ?_⟩
    · intro i; dsimp only [r]; split_ifs <;> norm_num
    · have hsum : ∑ i : Fin (d - 1), r i = 6 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => if k < 2 then (1 : ℝ) else if k < 4 then 2 else 0)]
        have hsplit : Finset.range (d - 1) = Finset.range 4 ∪ (Finset.range (d - 1) \ Finset.range 4) := by
          ext k; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]; omega
        rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
        have hrest : ∑ k ∈ Finset.range (d - 1) \ Finset.range 4,
            (if k < 2 then (1 : ℝ) else if k < 4 then 2 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hk
          split_ifs <;> first | omega | rfl
        rw [hrest, add_zero]
        simp [Finset.sum_range_succ]
        norm_num
      have hprod : ∏ i : Fin (d - 1), (Polynomial.X - Polynomial.C (r i)) =
          Polynomial.X ^ (d - 5) * (Polynomial.X - 1) ^ 2 * (Polynomial.X - 2) ^ 2 := by
        rw [Fin.prod_univ_eq_prod_range (fun k =>
          Polynomial.X - Polynomial.C (if k < 2 then (1 : ℝ) else if k < 4 then 2 else 0))]
        have hsplit : Finset.range (d - 1) = Finset.range 4 ∪ (Finset.range (d - 1) \ Finset.range 4) := by
          ext k; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]; omega
        rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
        have hfirst : ∏ k ∈ Finset.range 4,
            (Polynomial.X - Polynomial.C (if k < 2 then (1 : ℝ) else if k < 4 then 2 else 0)) =
            (Polynomial.X - 1) ^ 2 * (Polynomial.X - 2) ^ 2 := by
          simp [Finset.prod_range_succ, map_ofNat]
          ring
        have hrest : ∏ k ∈ Finset.range (d - 1) \ Finset.range 4,
            (Polynomial.X - Polynomial.C (if k < 2 then (1 : ℝ) else if k < 4 then 2 else 0)) =
            Polynomial.X ^ (d - 5) := by
          have hconst : ∀ k ∈ Finset.range (d - 1) \ Finset.range 4,
              Polynomial.X - Polynomial.C (if k < 2 then (1 : ℝ) else if k < 4 then 2 else 0) =
              Polynomial.X := fun k hk => by
            simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hk
            split_ifs with h1 h2
            · omega
            · omega
            · simp
          rw [Finset.prod_congr rfl hconst, Finset.prod_const,
              Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.range_mono (by omega : 4 ≤ d - 1)),
              Finset.card_range, Finset.card_range]
          congr 1
        rw [hfirst, hrest]; ring
      rw [hsum, hprod]
      unfold gNonExt
      simp only [map_ofNat]
      ring
  · -- 2. Non-extendability
    rintro ⟨T', hT'R, hT'eq⟩
    let xdm1 : polyLe d := ⟨Polynomial.X ^ (d - 1), tb_mem_polyLe_iff.mpr (by simp)⟩
    set q : Polynomial ℝ := (T' xdm1).1
    have hq_deg : q.natDegree ≤ d := tb_mem_polyLe_iff.mp (T' xdm1).2
    set α : ℝ := q.coeff d
    set c1 : ℝ := q.coeff (d - 1)
    let Tg_f0 : ℝ → Polynomial ℝ := fun r =>
      Polynomial.X ^ d + Polynomial.C (23 * r ^ 2) * Polynomial.X ^ (d - 2) +
      Polynomial.C (33 * r ^ 3) * Polynomial.X ^ (d - 3) +
      Polynomial.C (68 / 3 * r ^ 4) * Polynomial.X ^ (d - 4) +
      Polynomial.C (6 * r ^ 5) * Polynomial.X ^ (d - 5)
    have hW_R : ∀ r : ℝ, IsRealRooted (Tg_f0 r - Polynomial.C ((d : ℝ) * r) * q) := by
      intro r
      let f0 : Polynomial ℝ := (Polynomial.X - Polynomial.C r) ^ d +
        Polynomial.C ((d : ℝ) * r) * Polynomial.X ^ (d - 1)
      have hf0_deg : f0.natDegree ≤ d := by
        dsimp only [f0]
        apply le_trans (Polynomial.natDegree_add_le _ _)
        apply max_le
        · calc ((Polynomial.X - Polynomial.C r) ^ d).natDegree
              ≤ d * (Polynomial.X - Polynomial.C r).natDegree := Polynomial.natDegree_pow_le
            _ = d := by simp
        · calc (Polynomial.C ((d : ℝ) * r) * Polynomial.X ^ (d - 1)).natDegree
              ≤ (Polynomial.X ^ (d - 1)).natDegree := Polynomial.natDegree_C_mul_le _ _
            _ ≤ d := by simp
      have hf0_c1 : f0.coeff (d - 1) = 0 := by
        dsimp only [f0]
        rw [Polynomial.coeff_add, coeff_X_sub_C_pow, ite_eq_left (by omega : d - 1 ≤ d),
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
        have hsub : d - (d - 1) = 1 := by omega
        have hch : Nat.choose d (d - 1) = d := by
          rw [← Nat.choose_symm (by omega : d - 1 ≤ d), hsub, Nat.choose_one_right]
        rw [hsub, hch, pow_one]; ring
      have hf0_mem : f0 ∈ polyZeroSum d := tb_mem_polyZeroSum_iff.mpr ⟨hf0_deg, hf0_c1⟩
      have hf_mem : (Polynomial.X - Polynomial.C r) ^ d ∈ polyLe d :=
        tb_mem_polyLe_iff.mpr (by
          calc ((Polynomial.X - Polynomial.C r) ^ d).natDegree
              ≤ d * (Polynomial.X - Polynomial.C r).natDegree := Polynomial.natDegree_pow_le
            _ = d := by simp)
      have hlin_sub : (⟨(Polynomial.X - Polynomial.C r) ^ d, hf_mem⟩ : polyLe d) =
          ⟨f0, tb_mem_polyLe_iff.mpr hf0_deg⟩ - ((d : ℝ) * r) • xdm1 := by
        apply Subtype.ext
        change (Polynomial.X - Polynomial.C r) ^ d =
          f0 - ((d : ℝ) * r) • Polynomial.X ^ (d - 1)
        dsimp only [f0]
        rw [Polynomial.smul_eq_C_mul]
        ring
      have hTg_eq : TgOp d d (gNonExt d) f0 = Tg_f0 r := by
        ext m
        rw [tb_coeff_TgOp]
        have hf0_coeff : ∀ j : ℕ, j ≠ 1 → j ≤ d → normCoeff d f0 j = (-r) ^ j := by
          intro j hj1 hjd
          unfold normCoeff
          dsimp only [f0]
          rw [Polynomial.coeff_add, coeff_X_sub_C_pow, ite_eq_left (by omega : d - j ≤ d),
              Nat.sub_sub_self hjd, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              ite_eq_right (by omega : d - j ≠ d - 1), mul_zero, add_zero,
              Nat.choose_symm hjd]
          have hch_ne : (Nat.choose d j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjd).ne'
          field_simp [hch_ne]
        dsimp only [Tg_f0]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hmd : m ≤ d
        · by_cases hm1 : d - m = 1
          · rw [ite_eq_right (fun h => h.2 hm1)]
            have h0 : m ≠ d := by omega
            have h2 : m ≠ d - 2 := by omega
            have h3 : m ≠ d - 3 := by omega
            have h4 : m ≠ d - 4 := by omega
            have h5 : m ≠ d - 5 := by omega
            simp [h0, h2, h3, h4, h5]
          · rw [ite_eq_left ⟨hmd, hm1⟩, hf0_coeff (d - m) hm1 (by omega)]
            unfold normCoeff
            have hch_ne : (Nat.choose d (d - m) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
            rw [Nat.sub_sub_self hmd, mul_div_cancel₀ _ hch_ne]
            by_cases h0 : m = d
            · rw [h0]
              have h2 : d ≠ d - 2 := by omega
              have h3 : d ≠ d - 3 := by omega
              have h4 : d ≠ d - 4 := by omega
              have h5 : d ≠ d - 5 := by omega
              simp [hg_d, h2, h3, h4, h5]
            · by_cases h2 : m = d - 2
              · rw [h2]
                have hsub : d - (d - 2) = 2 := by omega
                have h0' : d - 2 ≠ d := by omega
                have h3 : d - 2 ≠ d - 3 := by omega
                have h4 : d - 2 ≠ d - 4 := by omega
                have h5 : d - 2 ≠ d - 5 := by omega
                rw [hsub, hg_d2]
                simp [h0', h3, h4, h5]; ring
              · by_cases h3 : m = d - 3
                · rw [h3]
                  have hsub : d - (d - 3) = 3 := by omega
                  have h0' : d - 3 ≠ d := by omega
                  have h2' : d - 3 ≠ d - 2 := by omega
                  have h4 : d - 3 ≠ d - 4 := by omega
                  have h5 : d - 3 ≠ d - 5 := by omega
                  rw [hsub, hg_d3]
                  simp [h0', h2', h4, h5]; ring
                · by_cases h4 : m = d - 4
                  · rw [h4]
                    have hsub : d - (d - 4) = 4 := by omega
                    have h0' : d - 4 ≠ d := by omega
                    have h2' : d - 4 ≠ d - 2 := by omega
                    have h3' : d - 4 ≠ d - 3 := by omega
                    have h5 : d - 4 ≠ d - 5 := by omega
                    rw [hsub, hg_d4]
                    simp [h0', h2', h3', h5]; ring
                  · by_cases h5 : m = d - 5
                    · rw [h5]
                      have hsub : d - (d - 5) = 5 := by omega
                      have h0' : d - 5 ≠ d := by omega
                      have h2' : d - 5 ≠ d - 2 := by omega
                      have h3' : d - 5 ≠ d - 3 := by omega
                      have h4' : d - 5 ≠ d - 4 := by omega
                      rw [hsub, hg_d5]
                      simp [h0', h2', h3', h4']; ring
                    · have hlt : m < d - 5 := by omega
                      rw [hg_lt m hlt]
                      simp [h0, h2, h3, h4, h5]
        · rw [ite_eq_right (fun h => hmd h.1)]
          have h0 : m ≠ d := by omega
          have h2 : m ≠ d - 2 := by omega
          have h3 : m ≠ d - 3 := by omega
          have h4 : m ≠ d - 4 := by omega
          have h5 : m ≠ d - 5 := by omega
          simp [h0, h2, h3, h4, h5]
      have hTR := hT'R ⟨(Polynomial.X - Polynomial.C r) ^ d, hf_mem⟩ ((Polynomial.Splits.X_sub_C r).pow d)
      rw [hlin_sub, map_sub, map_smul] at hTR
      have heq' : (T' ⟨f0, tb_mem_polyLe_iff.mpr hf0_deg⟩ - ((d : ℝ) * r) • T' xdm1).1 =
          Tg_f0 r - Polynomial.C ((d : ℝ) * r) * q := by
        change (T' ⟨f0, tb_mem_polyLe_iff.mpr hf0_deg⟩).1 - ((d : ℝ) * r) • q = _
        rw [hT'eq ⟨f0, tb_mem_polyLe_iff.mpr hf0_deg⟩ hf0_mem, hTg_eq, Polynomial.smul_eq_C_mul]
      rwa [heq'] at hTR
    have hW_deg : ∀ r : ℝ, (Tg_f0 r - Polynomial.C ((d : ℝ) * r) * q).natDegree ≤ d := by
      intro r
      apply le_trans (Polynomial.natDegree_sub_le _ _)
      apply max_le
      · dsimp only [Tg_f0]
        repeat' apply le_trans (Polynomial.natDegree_add_le _ _); apply max_le
        · simp
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans hq_deg
    -- Split on α = 0 vs α ≠ 0
    by_cases hα : α = 0
    · -- Case 1: α = 0, rescale t = r * u, divide by r^d
      let rseq : ℕ → ℝ := fun n => (n : ℝ) + 1
      have hr_pos : ∀ n, 0 < rseq n := fun n => by dsimp only [rseq]; positivity
      have hr_inv_tend : Filter.Tendsto (fun n => (rseq n)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      let Pseq : ℕ → Polynomial ℝ := fun n =>
        Polynomial.C ((rseq n ^ d)⁻¹) *
          (Tg_f0 (rseq n) - Polynomial.C ((d : ℝ) * rseq n) * q).comp
            (Polynomial.C (rseq n) * Polynomial.X)
      let Plim : Polynomial ℝ :=
        Polynomial.X ^ d - Polynomial.C ((d : ℝ) * c1) * Polynomial.X ^ (d - 1) +
        Polynomial.C 23 * Polynomial.X ^ (d - 2) + Polynomial.C 33 * Polynomial.X ^ (d - 3) +
        Polynomial.C (68 / 3 : ℝ) * Polynomial.X ^ (d - 4) + Polynomial.C 6 * Polynomial.X ^ (d - 5)
      have hPseq_deg : ∀ n, (Pseq n).natDegree ≤ d := fun n => by
        dsimp only [Pseq]
        calc (Polynomial.C ((rseq n ^ d)⁻¹) *
              (Tg_f0 (rseq n) - Polynomial.C ((d : ℝ) * rseq n) * q).comp
                (Polynomial.C (rseq n) * Polynomial.X)).natDegree
            ≤ ((Tg_f0 (rseq n) - Polynomial.C ((d : ℝ) * rseq n) * q).comp
                (Polynomial.C (rseq n) * Polynomial.X)).natDegree := Polynomial.natDegree_C_mul_le _ _
          _ ≤ (Tg_f0 (rseq n) - Polynomial.C ((d : ℝ) * rseq n) * q).natDegree *
                (Polynomial.C (rseq n) * Polynomial.X).natDegree := Polynomial.natDegree_comp_le
          _ ≤ d * 1 := Nat.mul_le_mul (hW_deg (rseq n)) (by
                rw [Polynomial.natDegree_C_mul (hr_pos n).ne']; simp)
          _ = d := mul_one d
      have hPseq_R : ∀ n, IsRealRooted (Pseq n) := fun n =>
        Polynomial.Splits.C_mul (tb_isRealRooted_comp_C_mul_X (hW_R (rseq n)) (hr_pos n).ne') _
      have hPtend : ∀ k : ℕ, Filter.Tendsto (fun n => (Pseq n).coeff k) Filter.atTop (nhds (Plim.coeff k)) := by
        intro k
        have hcoeff_eq : ∀ n : ℕ, (Pseq n).coeff k =
            (rseq n ^ d)⁻¹ * ((Tg_f0 (rseq n)).coeff k * rseq n ^ k) -
            (rseq n ^ d)⁻¹ * ((d : ℝ) * rseq n * q.coeff k * rseq n ^ k) := fun n => by
          dsimp only [Pseq]
          rw [Polynomial.coeff_C_mul, tb_coeff_comp_C_mul_X, Polynomial.coeff_sub,
              Polynomial.coeff_C_mul]
          ring
        simp_rw [hcoeff_eq]
        by_cases hkd : k ≤ d
        · -- Tg_f0 part is constant in n!
          have h1_const : ∀ n : ℕ, (rseq n ^ d)⁻¹ * ((Tg_f0 (rseq n)).coeff k * rseq n ^ k) =
              (if k = d then (1 : ℝ) else if k = d - 2 then 23 else if k = d - 3 then 33
               else if k = d - 4 then 68 / 3 else if k = d - 5 then 6 else 0) := fun n => by
            have hrn : rseq n ≠ 0 := (hr_pos n).ne'
            dsimp only [Tg_f0]
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            by_cases h0 : k = d
            · rw [h0]
              have h2 : d ≠ d - 2 := by omega
              have h3 : d ≠ d - 3 := by omega
              have h4 : d ≠ d - 4 := by omega
              have h5 : d ≠ d - 5 := by omega
              simp [h2, h3, h4, h5, inv_mul_cancel₀ (pow_ne_zero d hrn)]
            · by_cases h2 : k = d - 2
              · rw [h2]
                have h0' : d - 2 ≠ d := by omega
                have h3 : d - 2 ≠ d - 3 := by omega
                have h4 : d - 2 ≠ d - 4 := by omega
                have h5 : d - 2 ≠ d - 5 := by omega
                simp only [h0', ↓reduceIte, h3, h4, h5, zero_add, add_zero, mul_one, mul_zero]
                have hp : rseq n ^ d = rseq n ^ 2 * rseq n ^ (d - 2) := by
                  rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ d)]
                rw [hp]
                field_simp [pow_ne_zero 2 hrn, pow_ne_zero (d - 2) hrn]
              · by_cases h3 : k = d - 3
                · rw [h3]
                  have h0' : d - 3 ≠ d := by omega
                  have h2' : d - 3 ≠ d - 2 := by omega
                  have h4 : d - 3 ≠ d - 4 := by omega
                  have h5 : d - 3 ≠ d - 5 := by omega
                  simp only [h0', h2', ↓reduceIte, h4, h5, zero_add, add_zero, mul_one, mul_zero]
                  have hp : rseq n ^ d = rseq n ^ 3 * rseq n ^ (d - 3) := by
                    rw [← pow_add, Nat.add_sub_of_le (by omega : 3 ≤ d)]
                  rw [hp]
                  field_simp [pow_ne_zero 3 hrn, pow_ne_zero (d - 3) hrn]
                · by_cases h4 : k = d - 4
                  · rw [h4]
                    have h0' : d - 4 ≠ d := by omega
                    have h2' : d - 4 ≠ d - 2 := by omega
                    have h3' : d - 4 ≠ d - 3 := by omega
                    have h5 : d - 4 ≠ d - 5 := by omega
                    simp only [h0', h2', h3', ↓reduceIte, h5, zero_add, add_zero, mul_one, mul_zero]
                    have hp : rseq n ^ d = rseq n ^ 4 * rseq n ^ (d - 4) := by
                      rw [← pow_add, Nat.add_sub_of_le (by omega : 4 ≤ d)]
                    rw [hp]
                    field_simp [pow_ne_zero 4 hrn, pow_ne_zero (d - 4) hrn]
                  · by_cases h5 : k = d - 5
                    · rw [h5]
                      have h0' : d - 5 ≠ d := by omega
                      have h2' : d - 5 ≠ d - 2 := by omega
                      have h3' : d - 5 ≠ d - 3 := by omega
                      have h4' : d - 5 ≠ d - 4 := by omega
                      simp only [h0', h2', h3', h4', ↓reduceIte, zero_add, add_zero, mul_one, mul_zero]
                      have hp : rseq n ^ d = rseq n ^ 5 * rseq n ^ (d - 5) := by
                        rw [← pow_add, Nat.add_sub_of_le (by omega : 5 ≤ d)]
                      rw [hp]
                      field_simp [pow_ne_zero 5 hrn, pow_ne_zero (d - 5) hrn]
                    · simp [h0, h2, h3, h4, h5]
          have h2_tend : Filter.Tendsto
              (fun n => (rseq n ^ d)⁻¹ * ((d : ℝ) * rseq n * q.coeff k * rseq n ^ k))
              Filter.atTop (nhds (if k = d - 1 then (d : ℝ) * c1 else 0)) := by
            by_cases hk0 : k = d
            · rw [hk0]
              have hq0 : q.coeff d = 0 := hα
              have hne1 : d ≠ d - 1 := by omega
              simp only [hq0, hne1, mul_zero, zero_mul, ↓reduceIte]
              exact tendsto_const_nhds
            · by_cases hk1 : k = d - 1
              · rw [hk1, ite_eq_left rfl]
                have hconst : ∀ n : ℕ, (rseq n ^ d)⁻¹ * ((d : ℝ) * rseq n * q.coeff (d - 1) * rseq n ^ (d - 1)) =
                    (d : ℝ) * c1 := fun n => by
                  have hrn : rseq n ≠ 0 := (hr_pos n).ne'
                  have hp : rseq n ^ d = rseq n * rseq n ^ (d - 1) := by
                    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
                  dsimp only [c1]
                  rw [hp]
                  field_simp [hrn, pow_ne_zero (d - 1) hrn]
                simp_rw [hconst]
                exact tendsto_const_nhds
              · rw [ite_eq_right hk1]
                have hrew : ∀ n : ℕ, (rseq n ^ d)⁻¹ * ((d : ℝ) * rseq n * q.coeff k * rseq n ^ k) =
                    ((d : ℝ) * q.coeff k) * ((rseq n)⁻¹) ^ (d - 1 - k) := fun n => by
                  have hrn : rseq n ≠ 0 := (hr_pos n).ne'
                  rw [inv_pow]
                  have hp : rseq n ^ d = rseq n * rseq n ^ k * rseq n ^ (d - 1 - k) := by
                    rw [← pow_succ', ← pow_add]; congr 1; omega
                  rw [hp]
                  field_simp [hrn, pow_ne_zero k hrn, pow_ne_zero (d - 1 - k) hrn]
                simp_rw [hrew]
                have h0 : ((d : ℝ) * q.coeff k) * (0 : ℝ) ^ (d - 1 - k) = 0 := by
                  rw [zero_pow (by omega), mul_zero]
                rw [← h0]
                exact tendsto_const_nhds.mul (hr_inv_tend.pow (d - 1 - k))
          have hlim_eq : Plim.coeff k =
              (if k = d then (1 : ℝ) else if k = d - 2 then 23 else if k = d - 3 then 33
               else if k = d - 4 then 68 / 3 else if k = d - 5 then 6 else 0) -
              (if k = d - 1 then (d : ℝ) * c1 else 0) := by
            dsimp only [Plim]
            simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow]
            split_ifs <;> first | omega | ring
          rw [hlim_eq]
          simp_rw [h1_const]
          exact tendsto_const_nhds.sub h2_tend
        · have h1z : ∀ n, (Tg_f0 (rseq n)).coeff k = 0 := fun n => by
            dsimp only [Tg_f0]
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            have h0 : k ≠ d := by omega
            have h2 : k ≠ d - 2 := by omega
            have h3 : k ≠ d - 3 := by omega
            have h4 : k ≠ d - 4 := by omega
            have h5 : k ≠ d - 5 := by omega
            simp [h0, h2, h3, h4, h5]
          have h2z : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have h3z : Plim.coeff k = 0 := by
            dsimp only [Plim]
            simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow]
            have h0 : k ≠ d := by omega
            have h1 : k ≠ d - 1 := by omega
            have h2 : k ≠ d - 2 := by omega
            have h3 : k ≠ d - 3 := by omega
            have h4 : k ≠ d - 4 := by omega
            have h5 : k ≠ d - 5 := by omega
            simp [h0, h1, h2, h3, h4, h5]
          simp [h1z, h2z, h3z]
      have hPlim_R : IsRealRooted Plim := tb_isRealRooted_of_tendsto hPseq_deg hPseq_R hPtend
      -- Factor Plim = X^(d-5) * G5, where G5.comp(-X) = -fc((d:ℝ)*c1)
      set G5 : Polynomial ℝ := Polynomial.X ^ 5 - Polynomial.C ((d : ℝ) * c1) * Polynomial.X ^ 4 +
        Polynomial.C 23 * Polynomial.X ^ 3 + Polynomial.C 33 * Polynomial.X ^ 2 +
        Polynomial.C (68 / 3 : ℝ) * Polynomial.X + Polynomial.C 6
      have hPlim_fac : Plim = Polynomial.X ^ (d - 5) * G5 := by
        dsimp only [Plim, G5]
        have h0 : Polynomial.X ^ (d - 5) * Polynomial.X ^ 5 = (Polynomial.X : Polynomial ℝ) ^ d := by
          rw [← pow_add, Nat.sub_add_cancel hd]
        have h1 : Polynomial.X ^ (d - 5) * Polynomial.X ^ 4 = (Polynomial.X : Polynomial ℝ) ^ (d - 1) := by
          rw [← pow_add]; congr 1; omega
        have h2 : Polynomial.X ^ (d - 5) * Polynomial.X ^ 3 = (Polynomial.X : Polynomial ℝ) ^ (d - 2) := by
          rw [← pow_add]; congr 1; omega
        have h3 : Polynomial.X ^ (d - 5) * Polynomial.X ^ 2 = (Polynomial.X : Polynomial ℝ) ^ (d - 3) := by
          rw [← pow_add]; congr 1; omega
        have h4 : Polynomial.X ^ (d - 5) * Polynomial.X = (Polynomial.X : Polynomial ℝ) ^ (d - 4) := by
          rw [← pow_succ]; congr 1; omega
        linear_combination -h0 + Polynomial.C ((d : ℝ) * c1) * h1 - Polynomial.C 23 * h2 -
          Polynomial.C 33 * h3 - Polynomial.C (68 / 3 : ℝ) * h4
      have hG5_ne : G5 ≠ 0 := fun h => by
        have hc0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) h
        dsimp only [G5] at hc0
        simp at hc0
      have hG5_R : IsRealRooted G5 :=
        tb_isRealRooted_of_mul_right (pow_ne_zero (d - 5) Polynomial.X_ne_zero) hG5_ne (hPlim_fac ▸ hPlim_R)
      have hG5_neg : IsRealRooted (Polynomial.C (-1 : ℝ) * G5.comp (Polynomial.C (-1 : ℝ) * Polynomial.X)) :=
        Polynomial.Splits.C_mul (tb_isRealRooted_comp_C_mul_X hG5_R (by norm_num)) _
      have hfc_eq : Polynomial.C (-1 : ℝ) * G5.comp (Polynomial.C (-1 : ℝ) * Polynomial.X) =
          Polynomial.X ^ 5 + Polynomial.C ((d : ℝ) * c1) * Polynomial.X ^ 4 +
          Polynomial.C 23 * Polynomial.X ^ 3 - Polynomial.C 33 * Polynomial.X ^ 2 +
          Polynomial.C (68 / 3 : ℝ) * Polynomial.X - Polynomial.C 6 := by
        dsimp only [G5]
        simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
          Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp, map_neg, map_one]
        ring
      rw [hfc_eq] at hG5_neg
      exact not_isRealRooted_fc ((d : ℝ) * c1) hG5_neg
    · -- Case 2: α ≠ 0, integer powers r_n = (n+1)^5, t = (n+1)^4 * w, divide by (n+1)^(4d+5)
      let mseq : ℕ → ℝ := fun n => (n : ℝ) + 1
      have hm_pos : ∀ n, 0 < mseq n := fun n => by dsimp only [mseq]; positivity
      have hm_inv_tend : Filter.Tendsto (fun n => (mseq n)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      let Pseq : ℕ → Polynomial ℝ := fun n =>
        Polynomial.C ((mseq n ^ (4 * d + 5))⁻¹) *
          (Tg_f0 (mseq n ^ 5) - Polynomial.C ((d : ℝ) * mseq n ^ 5) * q).comp
            (Polynomial.C (mseq n ^ 4) * Polynomial.X)
      let Plim : Polynomial ℝ :=
        Polynomial.C (-((d : ℝ) * α)) * Polynomial.X ^ d + Polynomial.C 6 * Polynomial.X ^ (d - 5)
      have hPseq_deg : ∀ n, (Pseq n).natDegree ≤ d := fun n => by
        dsimp only [Pseq]
        calc (Polynomial.C ((mseq n ^ (4 * d + 5))⁻¹) *
              (Tg_f0 (mseq n ^ 5) - Polynomial.C ((d : ℝ) * mseq n ^ 5) * q).comp
                (Polynomial.C (mseq n ^ 4) * Polynomial.X)).natDegree
            ≤ ((Tg_f0 (mseq n ^ 5) - Polynomial.C ((d : ℝ) * mseq n ^ 5) * q).comp
                (Polynomial.C (mseq n ^ 4) * Polynomial.X)).natDegree := Polynomial.natDegree_C_mul_le _ _
          _ ≤ (Tg_f0 (mseq n ^ 5) - Polynomial.C ((d : ℝ) * mseq n ^ 5) * q).natDegree *
                (Polynomial.C (mseq n ^ 4) * Polynomial.X).natDegree := Polynomial.natDegree_comp_le
          _ ≤ d * 1 := Nat.mul_le_mul (hW_deg (mseq n ^ 5)) (by
                rw [Polynomial.natDegree_C_mul (pow_ne_zero 4 (hm_pos n).ne')]; simp)
          _ = d := mul_one d
      have hPseq_R : ∀ n, IsRealRooted (Pseq n) := fun n =>
        Polynomial.Splits.C_mul (tb_isRealRooted_comp_C_mul_X (hW_R (mseq n ^ 5))
          (pow_ne_zero 4 (hm_pos n).ne')) _
      have hPtend : ∀ k : ℕ, Filter.Tendsto (fun n => (Pseq n).coeff k) Filter.atTop (nhds (Plim.coeff k)) := by
        intro k
        have hcoeff_eq : ∀ n : ℕ, (Pseq n).coeff k =
            (mseq n ^ (4 * d + 5))⁻¹ * ((Tg_f0 (mseq n ^ 5)).coeff k * (mseq n ^ 4) ^ k) -
            (mseq n ^ (4 * d + 5))⁻¹ * ((d : ℝ) * mseq n ^ 5 * q.coeff k * (mseq n ^ 4) ^ k) := fun n => by
          dsimp only [Pseq]
          rw [Polynomial.coeff_C_mul, tb_coeff_comp_C_mul_X, Polynomial.coeff_sub,
              Polynomial.coeff_C_mul]
          ring
        simp_rw [hcoeff_eq]
        by_cases hkd : k ≤ d
        · have h1_tend : Filter.Tendsto
              (fun n => (mseq n ^ (4 * d + 5))⁻¹ * ((Tg_f0 (mseq n ^ 5)).coeff k * (mseq n ^ 4) ^ k))
              Filter.atTop (nhds (if k = d - 5 then 6 else 0)) := by
            have hterm_pow : ∀ (c0 : ℝ) (e : ℕ) (he : 1 ≤ e),
                Filter.Tendsto (fun n => c0 * ((mseq n)⁻¹) ^ e) Filter.atTop (nhds 0) := by
              intro c0 e he
              have h0 : c0 * (0 : ℝ) ^ e = 0 := by rw [zero_pow (by omega), mul_zero]
              rw [← h0]
              exact tendsto_const_nhds.mul (hm_inv_tend.pow e)
            by_cases h0 : k = d
            · rw [h0, ite_eq_right (by omega : d ≠ d - 5)]
              have hrew : ∀ n : ℕ, (mseq n ^ (4 * d + 5))⁻¹ * ((Tg_f0 (mseq n ^ 5)).coeff d * (mseq n ^ 4) ^ d) =
                  1 * ((mseq n)⁻¹) ^ 5 := fun n => by
                have hmn : mseq n ≠ 0 := (hm_pos n).ne'
                dsimp only [Tg_f0]
                have h2 : d ≠ d - 2 := by omega
                have h3 : d ≠ d - 3 := by omega
                have h4 : d ≠ d - 4 := by omega
                have h5 : d ≠ d - 5 := by omega
                simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                  ↓reduceIte, h2, h3, h4, h5, mul_zero, add_zero, one_mul]
                rw [inv_pow, ← pow_mul, pow_add]
                field_simp [pow_ne_zero (4 * d) hmn, pow_ne_zero 5 hmn]
              simp_rw [hrew]; exact hterm_pow 1 5 (by omega)
            · by_cases h2 : k = d - 2
              · rw [h2, ite_eq_right (by omega : d - 2 ≠ d - 5)]
                have hrew : ∀ n : ℕ, (mseq n ^ (4 * d + 5))⁻¹ * ((Tg_f0 (mseq n ^ 5)).coeff (d - 2) * (mseq n ^ 4) ^ (d - 2)) =
                    23 * ((mseq n)⁻¹) ^ 3 := fun n => by
                  have hmn : mseq n ≠ 0 := (hm_pos n).ne'
                  dsimp only [Tg_f0]
                  have h0' : d - 2 ≠ d := by omega
                  have h3 : d - 2 ≠ d - 3 := by omega
                  have h4 : d - 2 ≠ d - 4 := by omega
                  have h5 : d - 2 ≠ d - 5 := by omega
                  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                    h0', ↓reduceIte, h3, h4, h5, mul_one, mul_zero, zero_add, add_zero]
                  have hp : mseq n ^ (4 * d + 5) = (mseq n ^ 5) ^ 2 * (mseq n ^ 4) ^ (d - 2) * mseq n ^ 3 := by
                    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
                  rw [hp, inv_pow]
                  field_simp [pow_ne_zero 2 (pow_ne_zero 5 hmn), pow_ne_zero (d - 2) (pow_ne_zero 4 hmn),
                    pow_ne_zero 3 hmn]
                simp_rw [hrew]; exact hterm_pow 23 3 (by omega)
              · by_cases h3 : k = d - 3
                · rw [h3, ite_eq_right (by omega : d - 3 ≠ d - 5)]
                  have hrew : ∀ n : ℕ, (mseq n ^ (4 * d + 5))⁻¹ * ((Tg_f0 (mseq n ^ 5)).coeff (d - 3) * (mseq n ^ 4) ^ (d - 3)) =
                      33 * ((mseq n)⁻¹) ^ 2 := fun n => by
                    have hmn : mseq n ≠ 0 := (hm_pos n).ne'
                    dsimp only [Tg_f0]
                    have h0' : d - 3 ≠ d := by omega
                    have h2' : d - 3 ≠ d - 2 := by omega
                    have h4 : d - 3 ≠ d - 4 := by omega
                    have h5 : d - 3 ≠ d - 5 := by omega
                    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                      h0', h2', ↓reduceIte, h4, h5, mul_one, mul_zero, zero_add, add_zero]
                    have hp : mseq n ^ (4 * d + 5) = (mseq n ^ 5) ^ 3 * (mseq n ^ 4) ^ (d - 3) * mseq n ^ 2 := by
                      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
                    rw [hp, inv_pow]
                    field_simp [pow_ne_zero 3 (pow_ne_zero 5 hmn), pow_ne_zero (d - 3) (pow_ne_zero 4 hmn),
                      pow_ne_zero 2 hmn]
                  simp_rw [hrew]; exact hterm_pow 33 2 (by omega)
                · by_cases h4 : k = d - 4
                  · rw [h4, ite_eq_right (by omega : d - 4 ≠ d - 5)]
                    have hrew : ∀ n : ℕ, (mseq n ^ (4 * d + 5))⁻¹ * ((Tg_f0 (mseq n ^ 5)).coeff (d - 4) * (mseq n ^ 4) ^ (d - 4)) =
                        (68 / 3) * ((mseq n)⁻¹) ^ 1 := fun n => by
                      have hmn : mseq n ≠ 0 := (hm_pos n).ne'
                      dsimp only [Tg_f0]
                      have h0' : d - 4 ≠ d := by omega
                      have h2' : d - 4 ≠ d - 2 := by omega
                      have h3' : d - 4 ≠ d - 3 := by omega
                      have h5 : d - 4 ≠ d - 5 := by omega
                      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                        h0', h2', h3', ↓reduceIte, h5, mul_one, mul_zero, zero_add, add_zero]
                      have hp : mseq n ^ (4 * d + 5) = (mseq n ^ 5) ^ 4 * (mseq n ^ 4) ^ (d - 4) * mseq n := by
                        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_succ]; congr 1; omega
                      rw [hp, inv_pow, pow_one]
                      field_simp [pow_ne_zero 4 (pow_ne_zero 5 hmn), pow_ne_zero (d - 4) (pow_ne_zero 4 hmn), hmn]
                    simp_rw [hrew]; exact hterm_pow (68 / 3) 1 (by omega)
                  · by_cases h5 : k = d - 5
                    · rw [h5, ite_eq_left rfl]
                      have hrew : ∀ n : ℕ, (mseq n ^ (4 * d + 5))⁻¹ * ((Tg_f0 (mseq n ^ 5)).coeff (d - 5) * (mseq n ^ 4) ^ (d - 5)) =
                          6 := fun n => by
                        have hmn : mseq n ≠ 0 := (hm_pos n).ne'
                        dsimp only [Tg_f0]
                        have h0' : d - 5 ≠ d := by omega
                        have h2' : d - 5 ≠ d - 2 := by omega
                        have h3' : d - 5 ≠ d - 3 := by omega
                        have h4' : d - 5 ≠ d - 4 := by omega
                        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                          h0', h2', h3', h4', ↓reduceIte, mul_one, mul_zero, zero_add, add_zero]
                        have hp : mseq n ^ (4 * d + 5) = (mseq n ^ 5) ^ 5 * (mseq n ^ 4) ^ (d - 5) := by
                          rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
                        rw [hp]
                        field_simp [pow_ne_zero 5 (pow_ne_zero 5 hmn), pow_ne_zero (d - 5) (pow_ne_zero 4 hmn)]
                      simp_rw [hrew]; exact tendsto_const_nhds
                    · rw [ite_eq_right h5]
                      have hz : ∀ n : ℕ, (Tg_f0 (mseq n ^ 5)).coeff k = 0 := fun n => by
                        dsimp only [Tg_f0]
                        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                          h0, h2, h3, h4, h5, ↓reduceIte, mul_zero, add_zero]
                      simp [hz]
          have h2_tend : Filter.Tendsto
              (fun n => (mseq n ^ (4 * d + 5))⁻¹ * ((d : ℝ) * mseq n ^ 5 * q.coeff k * (mseq n ^ 4) ^ k))
              Filter.atTop (nhds (if k = d then (d : ℝ) * α else 0)) := by
            by_cases h0 : k = d
            · rw [h0, ite_eq_left rfl]
              have hrew : ∀ n : ℕ, (mseq n ^ (4 * d + 5))⁻¹ * ((d : ℝ) * mseq n ^ 5 * q.coeff d * (mseq n ^ 4) ^ d) =
                  (d : ℝ) * α := fun n => by
                have hmn : mseq n ≠ 0 := (hm_pos n).ne'
                have hp : mseq n ^ (4 * d + 5) = mseq n ^ 5 * (mseq n ^ 4) ^ d := by
                  rw [← pow_mul, ← pow_add]; congr 1; omega
                dsimp only [α]
                rw [hp]
                field_simp [pow_ne_zero 5 hmn, pow_ne_zero d (pow_ne_zero 4 hmn)]
              simp_rw [hrew]; exact tendsto_const_nhds
            · rw [ite_eq_right h0]
              have hrew : ∀ n : ℕ, (mseq n ^ (4 * d + 5))⁻¹ * ((d : ℝ) * mseq n ^ 5 * q.coeff k * (mseq n ^ 4) ^ k) =
                  ((d : ℝ) * q.coeff k) * ((mseq n)⁻¹) ^ (4 * (d - k)) := fun n => by
                have hmn : mseq n ≠ 0 := (hm_pos n).ne'
                have hp : mseq n ^ (4 * d + 5) = mseq n ^ 5 * (mseq n ^ 4) ^ k * mseq n ^ (4 * (d - k)) := by
                  rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
                rw [hp, inv_pow]
                field_simp [pow_ne_zero 5 hmn, pow_ne_zero k (pow_ne_zero 4 hmn),
                  pow_ne_zero (4 * (d - k)) hmn]
              simp_rw [hrew]
              have hz : ((d : ℝ) * q.coeff k) * (0 : ℝ) ^ (4 * (d - k)) = 0 := by
                rw [zero_pow (by omega), mul_zero]
              rw [← hz]
              exact tendsto_const_nhds.mul (hm_inv_tend.pow (4 * (d - k)))
          have hlim_eq : Plim.coeff k =
              (if k = d - 5 then 6 else 0) - (if k = d then (d : ℝ) * α else 0) := by
            dsimp only [Plim]
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            split_ifs <;> first | omega | ring
          rw [hlim_eq]
          exact h1_tend.sub h2_tend
        · have h1z : ∀ n, (Tg_f0 (mseq n ^ 5)).coeff k = 0 := fun n => by
            dsimp only [Tg_f0]
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            have h0 : k ≠ d := by omega
            have h2 : k ≠ d - 2 := by omega
            have h3 : k ≠ d - 3 := by omega
            have h4 : k ≠ d - 4 := by omega
            have h5 : k ≠ d - 5 := by omega
            simp [h0, h2, h3, h4, h5]
          have h2z : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have h3z : Plim.coeff k = 0 := by
            dsimp only [Plim]
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            have h0 : k ≠ d := by omega
            have h5 : k ≠ d - 5 := by omega
            simp [h0, h5]
          simp [h1z, h2z, h3z]
      have hPlim_R : IsRealRooted Plim := tb_isRealRooted_of_tendsto hPseq_deg hPseq_R hPtend
      set B5 : Polynomial ℝ := Polynomial.C (-((d : ℝ) * α)) * Polynomial.X ^ 5 + Polynomial.C 6
      have hPlim_fac : Plim = Polynomial.X ^ (d - 5) * B5 := by
        dsimp only [Plim, B5]
        have h0 : Polynomial.X ^ (d - 5) * Polynomial.X ^ 5 = (Polynomial.X : Polynomial ℝ) ^ d := by
          rw [← pow_add, Nat.sub_add_cancel hd]
        linear_combination -Polynomial.C (-((d : ℝ) * α)) * h0
      have hc_ne : -((d : ℝ) * α) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hα)
      have hB5_deg : B5.natDegree = 5 := by
        dsimp only [B5]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · rw [Polynomial.natDegree_C_mul hc_ne]; simp
        · rw [Polynomial.natDegree_C_mul hc_ne]; simp
      have hB5_ne : B5 ≠ 0 := fun h => by rw [h] at hB5_deg; simp at hB5_deg
      have hB5_R : IsRealRooted B5 :=
        tb_isRealRooted_of_mul_right (pow_ne_zero (d - 5) Polynomial.X_ne_zero) hB5_ne (hPlim_fac ▸ hPlim_R)
      -- B5 has at most 1 real root (with multiplicity 1), contradicting natDegree = 5!
      have hB5_card5 : B5.roots.card = 5 := (Polynomial.splits_iff_card_roots.mp hB5_R).trans hB5_deg
      have hB5_simple : ∀ x : ℝ, B5.eval x = 0 → B5.rootMultiplicity x = 1 := by
        intro x hx
        have hx0 : x ≠ 0 := by
          intro h; subst h; dsimp only [B5] at hx; simp at hx
        have hder : B5.derivative.eval x ≠ 0 := by
          have hd' : B5.derivative = Polynomial.C (5 * -((d : ℝ) * α)) * Polynomial.X ^ 4 := by
            dsimp only [B5]
            simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
              Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C,
              mul_one, add_zero, Nat.cast_ofNat]
            rw [← mul_assoc, ← map_mul]
            have h4 : (5 - 1 : ℕ) = 4 := rfl
            rw [h4]
            congr 2; ring
          rw [hd', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          exact mul_ne_zero (mul_ne_zero (by norm_num) hc_ne) (pow_ne_zero 4 hx0)
        have hge : 1 ≤ B5.rootMultiplicity x := (Polynomial.rootMultiplicity_pos hB5_ne).mpr hx
        have hle : B5.rootMultiplicity x ≤ 1 := by
          by_contra hgt; push Not at hgt
          obtain ⟨q', hq'⟩ := (Polynomial.le_rootMultiplicity_iff hB5_ne).mp (by omega : 2 ≤ B5.rootMultiplicity x)
          have hd' := congrArg (Polynomial.eval x) (congrArg Polynomial.derivative hq')
          simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, sub_self] at hd'
          norm_num at hd'
          exact hder hd'
        omega
      have hB5_uniq : B5.roots.toFinset.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        have hrx : B5.eval x = 0 := (Polynomial.mem_roots hB5_ne).mp (Multiset.mem_toFinset.mp hx)
        have hry : B5.eval y = 0 := (Polynomial.mem_roots hB5_ne).mp (Multiset.mem_toFinset.mp hy)
        dsimp only [B5] at hrx hry
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X] at hrx hry
        have hpow_eq : x ^ 5 = y ^ 5 := by
          apply mul_left_cancel₀ hc_ne
          linarith
        exact (Odd.strictMono_pow (by decide : Odd 5)).injective hpow_eq
      have hcard_le : B5.roots.card ≤ 1 := by
        rw [← Multiset.toFinset_sum_count_eq B5.roots]
        calc ∑ x ∈ B5.roots.toFinset, Multiset.count x B5.roots
            = ∑ _x ∈ B5.roots.toFinset, 1 := Finset.sum_congr rfl fun x hx => by
                rw [Polynomial.count_roots B5]
                exact hB5_simple x ((Polynomial.mem_roots hB5_ne).mp (Multiset.mem_toFinset.mp hx))
          _ = B5.roots.toFinset.card := by simp
          _ ≤ 1 := hB5_uniq
      omega

/-! ### Section 4: Proof of Theorem 1.2 (2-Block Krawtchouk–Descartes–Euler–Rolle) -/

private noncomputable def fallingPoly (j : ℕ) : Polynomial ℝ :=
  ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℝ))

private lemma fallingPoly_monic (j : ℕ) : (fallingPoly j).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

private lemma fallingPoly_natDegree (j : ℕ) : (fallingPoly j).natDegree = j := by
  unfold fallingPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private lemma fallingPoly_eval_nat (j k : ℕ) :
    (fallingPoly j).eval (k : ℝ) = (k.descFactorial j : ℝ) := by
  induction j with
  | zero => simp [fallingPoly]
  | succ j ih =>
    unfold fallingPoly at ih ⊢
    rw [Finset.prod_range_succ, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases hjk : j ≤ k
    · rw [Nat.cast_sub hjk]; ring
    · have hzero : k.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [hzero]; simp

private lemma choose_ratio_descFactorial {d j k : ℕ} (hjk : j ≤ k) (hkd : k ≤ d) :
    (Nat.choose (d - j) (k - j) : ℝ) / (Nat.choose d k : ℝ) =
      ((Nat.factorial (d - j) : ℝ) / (Nat.factorial d : ℝ)) * (k.descFactorial j : ℝ) := by
  have h1 : Nat.choose (d - j) (k - j) * Nat.factorial (k - j) * Nat.factorial (d - k) =
      Nat.factorial (d - j) := by
    have hsub : d - j - (k - j) = d - k := by omega
    have := Nat.choose_mul_factorial_mul_factorial (by omega : k - j ≤ d - j)
    rwa [hsub] at this
  have h2 : Nat.choose d k * Nat.factorial k * Nat.factorial (d - k) = Nat.factorial d :=
    Nat.choose_mul_factorial_mul_factorial hkd
  have h3 : Nat.factorial (k - j) * k.descFactorial j = Nat.factorial k :=
    Nat.factorial_mul_descFactorial hjk
  have hnat : Nat.choose (d - j) (k - j) * Nat.factorial d =
      Nat.choose d k * Nat.factorial (d - j) * k.descFactorial j := by
    have hmul : (Nat.choose (d - j) (k - j) * Nat.factorial d) * (Nat.factorial (k - j) * Nat.factorial (d - k)) =
        (Nat.choose d k * Nat.factorial (d - j) * k.descFactorial j) *
          (Nat.factorial (k - j) * Nat.factorial (d - k)) := by
      calc (Nat.choose (d - j) (k - j) * Nat.factorial d) * (Nat.factorial (k - j) * Nat.factorial (d - k))
          = (Nat.choose (d - j) (k - j) * Nat.factorial (k - j) * Nat.factorial (d - k)) * Nat.factorial d := by ring
        _ = Nat.factorial (d - j) * (Nat.choose d k * Nat.factorial k * Nat.factorial (d - k)) := by rw [h1, h2]
        _ = Nat.factorial (d - j) * (Nat.choose d k * (Nat.factorial (k - j) * k.descFactorial j) * Nat.factorial (d - k)) := by rw [h3]
        _ = (Nat.choose d k * Nat.factorial (d - j) * k.descFactorial j) *
              (Nat.factorial (k - j) * Nat.factorial (d - k)) := by ring
    exact Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hmul
  have hcast : (Nat.choose (d - j) (k - j) : ℝ) * (Nat.factorial d : ℝ) =
      (Nat.choose d k : ℝ) * (Nat.factorial (d - j) : ℝ) * (k.descFactorial j : ℝ) := by
    exact_mod_cast hnat
  have hc_ne : (Nat.choose d k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
  have hf_ne : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
  field_simp [hc_ne, hf_ne]
  linarith

private noncomputable def krawtchoukQ (a b : ℕ) : Polynomial ℝ :=
  let d := a + b
  ∑ j ∈ Finset.range (b + 1),
    Polynomial.C ((Nat.choose b j : ℝ) * (-(d : ℝ) / (b : ℝ)) ^ j *
      ((Nat.factorial (d - j) : ℝ) / (Nat.factorial d : ℝ))) * fallingPoly j

private lemma normCoeff_twoBlock_eq_krawtchouk {a b d k : ℕ} (hb : 1 ≤ b) (hab : a + b = d) (hkd : k ≤ d) :
    normCoeff d ((Polynomial.X + Polynomial.C (b : ℝ)) ^ a * (Polynomial.X - Polynomial.C (a : ℝ)) ^ b) k =
      (b : ℝ) ^ k * (krawtchoukQ a b).eval (k : ℝ) := by
  subst hab
  set d := a + b
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_eq : Polynomial.X - Polynomial.C (a : ℝ) =
      (Polynomial.X + Polynomial.C (b : ℝ)) + Polynomial.C (-(d : ℝ)) := by
    dsimp only [d]; rw [Nat.cast_add]; simp only [map_neg, map_add]; ring
  have hexp : (Polynomial.X + Polynomial.C (b : ℝ)) ^ a * (Polynomial.X - Polynomial.C (a : ℝ)) ^ b =
      ∑ j ∈ Finset.range (b + 1),
        Polynomial.C ((Nat.choose b j : ℝ) * (-(d : ℝ)) ^ j) *
          (Polynomial.X + Polynomial.C (b : ℝ)) ^ (d - j) := by
    rw [hsub_eq, add_comm (Polynomial.X + Polynomial.C (b : ℝ)), add_pow (Polynomial.C (-(d : ℝ))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : (Polynomial.X + Polynomial.C (b : ℝ)) ^ a * (Polynomial.X + Polynomial.C (b : ℝ)) ^ (b - j) =
        (Polynomial.X + Polynomial.C (b : ℝ)) ^ (d - j) := by
      rw [← pow_add]; congr 1; dsimp only [d]; omega
    rw [← map_pow, ← Polynomial.C_eq_natCast, map_mul]
    linear_combination (Polynomial.C ((-(d : ℝ)) ^ j) * Polynomial.C (Nat.choose b j : ℝ)) * hpow
  have hcoeff_shift : ∀ (m r : ℕ), ((Polynomial.X + Polynomial.C (b : ℝ)) ^ m).coeff r =
      if r ≤ m then (Nat.choose m r : ℝ) * (b : ℝ) ^ (m - r) else 0 := by
    intro m r
    have h1 := coeff_X_sub_C_pow (-(b : ℝ)) m r
    have h2 : Polynomial.X - Polynomial.C (-(b : ℝ)) = Polynomial.X + Polynomial.C (b : ℝ) := by
      rw [map_neg, sub_neg_eq_add]
    rw [h2, neg_neg] at h1
    exact h1
  unfold normCoeff krawtchoukQ
  rw [hexp, Polynomial.finsetSum_coeff, Polynomial.eval_finsetSum, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  simp_rw [← div_eq_mul_inv]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.coeff_C_mul, hcoeff_shift (d - j) (d - k),
      Polynomial.eval_mul, Polynomial.eval_C, fallingPoly_eval_nat]
  by_cases hjk : j ≤ k
  · have hle : d - k ≤ d - j := by omega
    rw [ite_eq_left hle]
    have hsub1 : d - j - (d - k) = k - j := by omega
    rw [hsub1, ← Nat.choose_symm hle, hsub1]
    have hrat := choose_ratio_descFactorial hjk hkd
    have hpow : (b : ℝ) ^ k * (-(d : ℝ) / (b : ℝ)) ^ j = (-(d : ℝ)) ^ j * (b : ℝ) ^ (k - j) := by
      rw [div_pow]
      have hp : (b : ℝ) ^ j * (b : ℝ) ^ (k - j) = (b : ℝ) ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hjk]
      field_simp [pow_ne_zero j hb0]
      linear_combination (-(d : ℝ)) ^ j * hp.symm
    calc (Nat.choose b j : ℝ) * (-(d : ℝ)) ^ j * ((Nat.choose (d - j) (k - j) : ℝ) * (b : ℝ) ^ (k - j)) /
            (Nat.choose d k : ℝ)
        = (Nat.choose b j : ℝ) * ((-(d : ℝ)) ^ j * (b : ℝ) ^ (k - j)) *
            ((Nat.choose (d - j) (k - j) : ℝ) / (Nat.choose d k : ℝ)) := by ring
      _ = (Nat.choose b j : ℝ) * ((b : ℝ) ^ k * (-(d : ℝ) / (b : ℝ)) ^ j) *
            ((Nat.factorial (d - j) : ℝ) / (Nat.factorial d : ℝ) * (k.descFactorial j : ℝ)) := by
          rw [hpow, hrat]
      _ = (b : ℝ) ^ k * ((Nat.choose b j : ℝ) * (-(d : ℝ) / (b : ℝ)) ^ j *
            ((Nat.factorial (d - j) : ℝ) / (Nat.factorial d : ℝ)) * (k.descFactorial j : ℝ)) := by ring
  · have hnot : ¬ (d - k ≤ d - j) := by omega
    rw [ite_eq_right hnot, mul_zero, zero_div,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, mul_zero]

private lemma krawtchoukQ_natDegree {a b : ℕ} (hb : 1 ≤ b) :
    (krawtchoukQ a b).natDegree = b := by
  set d := a + b
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold krawtchoukQ
  rw [Finset.sum_range_succ]
  have hlc_ne : (Nat.choose b b : ℝ) * (-(d : ℝ) / (b : ℝ)) ^ b *
      ((Nat.factorial (d - b) : ℝ) / (Nat.factorial d : ℝ)) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero (by simp)
      exact pow_ne_zero b (div_ne_zero (neg_ne_zero.mpr hd0) hb0)
    · exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
        (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
  have hlast_deg : (Polynomial.C ((Nat.choose b b : ℝ) * (-(d : ℝ) / (b : ℝ)) ^ b *
      ((Nat.factorial (d - b) : ℝ) / (Nat.factorial d : ℝ))) * fallingPoly b).natDegree = b := by
    rw [Polynomial.natDegree_C_mul hlc_ne, fallingPoly_natDegree]
  have hinit_lt : (∑ j ∈ Finset.range b,
      Polynomial.C ((Nat.choose b j : ℝ) * (-(d : ℝ) / (b : ℝ)) ^ j *
        ((Nat.factorial (d - j) : ℝ) / (Nat.factorial d : ℝ))) * fallingPoly j).natDegree < b := by
    have hle : (∑ j ∈ Finset.range b,
        Polynomial.C ((Nat.choose b j : ℝ) * (-(d : ℝ) / (b : ℝ)) ^ j *
          ((Nat.factorial (d - j) : ℝ) / (Nat.factorial d : ℝ))) * fallingPoly j).natDegree ≤ b - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j hj
      have hjb : j < b := Finset.mem_range.mp hj
      calc (Polynomial.C _ * fallingPoly j).natDegree
          ≤ (fallingPoly j).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ = j := fallingPoly_natDegree j
        _ ≤ b - 1 := by omega
    omega
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (hlast_deg.symm ▸ hinit_lt), hlast_deg]

private lemma krawtchoukQ_evals {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (krawtchoukQ a b).eval 0 = 1 ∧
    (krawtchoukQ a b).eval 1 = 0 ∧
    (krawtchoukQ a b).eval 2 = -((a : ℝ) / ((b : ℝ) * ((a + b : ℕ) - 1 : ℝ))) ∧
    (krawtchoukQ a b).eval ((a + b : ℕ) : ℝ) = (-(a : ℝ) / (b : ℝ)) ^ b := by
  set d := a + b
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
    linarith
  have hfd_ne : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
  have hfd1_ne : (Nat.factorial (d - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hf1 : (Nat.factorial d : ℝ) = (d : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
    have hnat : Nat.factorial d = d * Nat.factorial (d - 1) := by
      have h1' : d = (d - 1) + 1 := by omega
      conv_lhs => rw [h1', Nat.factorial_succ]
      rw [← h1']
    exact_mod_cast hnat
  have hev : ∀ k : ℕ, (krawtchoukQ a b).eval (k : ℝ) =
      ∑ j ∈ Finset.range (b + 1),
        (Nat.choose b j : ℝ) * (-(d : ℝ) / (b : ℝ)) ^ j *
        ((Nat.factorial (d - j) : ℝ) / (Nat.factorial d : ℝ)) * (k.descFactorial j : ℝ) := by
    intro k
    unfold krawtchoukQ
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, fallingPoly_eval_nat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- eval 0 = 1
    have h0 := hev 0
    simp only [Nat.cast_zero] at h0
    rw [h0, Finset.sum_eq_single 0]
    · simp [div_self hfd_ne]
    · intro j _ hj0
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.pos_of_ne_zero hj0)]; simp
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · -- eval 1 = 0
    have h1 := hev 1
    simp only [Nat.cast_one] at h1
    rw [h1]
    have hsplit : Finset.range (b + 1) = {0, 1} ∪ (Finset.range (b + 1) \ {0, 1}) := by
      ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_sdiff, Finset.mem_range]; omega
    rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
    have hrest : ∑ j ∈ Finset.range (b + 1) \ {0, 1},
        (Nat.choose b j : ℝ) * (-(d : ℝ) / (b : ℝ)) ^ j *
        ((Nat.factorial (d - j) : ℝ) / (Nat.factorial d : ℝ)) * ((1 : ℕ).descFactorial j : ℝ) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
    rw [hrest, add_zero, Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero,
      Nat.descFactorial_zero, Nat.choose_one_right, pow_one, Nat.descFactorial_one,
      div_self hfd_ne]
    rw [hf1]
    field_simp [hb0, hd0, hfd1_ne]
    ring
  · -- eval 2 = -a / (b * (d - 1))
    have h2 := hev 2
    simp only [Nat.cast_ofNat] at h2
    rw [h2]
    by_cases hb1 : b = 1
    · subst hb1
      have hfd_eq : (d : ℝ) - 1 = (a : ℝ) := by dsimp only [d]; push_cast; ring
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero,
        Nat.descFactorial_zero, Nat.choose_one_right, pow_one, Nat.descFactorial_one,
        div_self hfd_ne]
      rw [hf1, hfd_eq]
      have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hd0, hfd1_ne, ha0]
      ring
    · have hb2 : 2 ≤ b := by omega
      have hsplit : Finset.range (b + 1) = {0, 1, 2} ∪ (Finset.range (b + 1) \ {0, 1, 2}) := by
        ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_sdiff, Finset.mem_range]; omega
      rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
      have hrest : ∑ j ∈ Finset.range (b + 1) \ {0, 1, 2},
          (Nat.choose b j : ℝ) * (-(d : ℝ) / (b : ℝ)) ^ j *
          ((Nat.factorial (d - j) : ℝ) / (Nat.factorial d : ℝ)) * ((2 : ℕ).descFactorial j : ℝ) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
      rw [hrest, add_zero]
      have h012 : ∑ j ∈ ({0, 1, 2} : Finset ℕ),
          (Nat.choose b j : ℝ) * (-(d : ℝ) / (b : ℝ)) ^ j *
          ((Nat.factorial (d - j) : ℝ) / (Nat.factorial d : ℝ)) * ((2 : ℕ).descFactorial j : ℝ) =
          1 + (b : ℝ) * (-(d : ℝ) / (b : ℝ)) * ((Nat.factorial (d - 1) : ℝ) / (Nat.factorial d : ℝ)) * 2 +
          (Nat.choose b 2 : ℝ) * (-(d : ℝ) / (b : ℝ)) ^ 2 *
            ((Nat.factorial (d - 2) : ℝ) / (Nat.factorial d : ℝ)) * 2 := by
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero,
          Nat.descFactorial_zero, Nat.choose_one_right, pow_one, Nat.descFactorial_one,
          div_self hfd_ne]
        have hd2 : ((2 : ℕ).descFactorial 2 : ℝ) = 2 := by
          norm_num [Nat.descFactorial_succ]
        rw [hd2]; ring
      rw [h012]
      have hch2 : (Nat.choose b 2 : ℝ) = (b : ℝ) * ((b : ℝ) - 1) / 2 := by
        rw [Nat.choose_two_right]
        have heven : 2 ∣ b * (b - 1) := (Nat.even_mul_pred_self b).two_dvd
        have hcast : ((b * (b - 1) / 2 : ℕ) : ℝ) * 2 = ((b * (b - 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel heven
        have hsub : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [Nat.cast_mul, hsub] at hcast; linarith
      have hf2 : (Nat.factorial d : ℝ) = (d : ℝ) * ((d : ℝ) - 1) * (Nat.factorial (d - 2) : ℝ) := by
        have hnat2 : Nat.factorial (d - 1) = (d - 1) * Nat.factorial (d - 2) := by
          have h1' : d - 1 = (d - 2) + 1 := by omega
          conv_lhs => rw [h1', Nat.factorial_succ]
          rw [← h1']
        have h2' : (Nat.factorial (d - 1) : ℝ) = ((d : ℝ) - 1) * (Nat.factorial (d - 2) : ℝ) := by
          have hcast : (Nat.factorial (d - 1) : ℝ) = ((d - 1 : ℕ) : ℝ) * (Nat.factorial (d - 2) : ℝ) := by
            exact_mod_cast hnat2
          rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
        rw [hf1, h2']; ring
      have hfd2_ne : (Nat.factorial (d - 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      have hd_cast : (d : ℝ) = (a : ℝ) + (b : ℝ) := by dsimp only [d]; push_cast; rfl
      rw [hch2]
      have ht1 : (Nat.factorial (d - 1) : ℝ) / (Nat.factorial d : ℝ) = (d : ℝ)⁻¹ := by
        rw [hf1]; field_simp [hd0, hfd1_ne]
      have ht2 : (Nat.factorial (d - 2) : ℝ) / (Nat.factorial d : ℝ) = ((d : ℝ) * ((d : ℝ) - 1))⁻¹ := by
        rw [hf2]; field_simp [hd0, hd1, hfd2_ne]
      rw [ht1, ht2]
      field_simp [hb0, hd0, hd1]
      linarith
  · -- eval d = (-a / b)^b
    have h := normCoeff_twoBlock_eq_krawtchouk hb (rfl : a + b = a + b) le_rfl
    unfold normCoeff at h
    rw [Nat.sub_self, Nat.choose_self, Nat.cast_one, div_one, Polynomial.coeff_zero_eq_eval_zero] at h
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_add, zero_sub] at h
    have hbd_ne : (b : ℝ) ^ (a + b) ≠ 0 := pow_ne_zero (a + b) hb0
    apply mul_left_cancel₀ hbd_ne
    rw [← h, div_pow, pow_add]
    field_simp [pow_ne_zero b hb0]

private lemma twoBlock_krawtchouk_factor {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    ∃ (C_ab : ℝ) (cs : List ℝ),
      C_ab ≠ 0 ∧
      cs.length = b - 1 ∧
      (∀ c ∈ cs, 2 < c ∧ c < ((a + b : ℕ) : ℝ)) ∧
      krawtchoukQ a b = (1 - Polynomial.X) *
        (Polynomial.C C_ab * (cs.map (fun c => Polynomial.X - Polynomial.C c)).prod) := by
  classical
  set d := a + b
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hQ0, hQ1, hQ2, hQd⟩ := krawtchoukQ_evals ha (by omega : 1 ≤ b)
  have hQdeg : (krawtchoukQ a b).natDegree = b := krawtchoukQ_natDegree (by omega)
  have hQne : krawtchoukQ a b ≠ 0 := fun h => by rw [h] at hQdeg; simp at hQdeg; omega
  -- Factor out (1 - X) from Q
  obtain ⟨Qquot', hQquot'⟩ := Polynomial.dvd_iff_isRoot.mpr hQ1
  set Qquot : Polynomial ℝ := -Qquot'
  have hQ_fac : krawtchoukQ a b = (1 - Polynomial.X) * Qquot := by
    dsimp only [Qquot]; rw [hQquot', map_one]; ring
  have hQquot_ne : Qquot ≠ 0 := fun h => hQne (by rw [hQ_fac, h, mul_zero])
  have h1mX_ne : (1 - Polynomial.X : Polynomial ℝ) ≠ 0 := fun h => by
    have := congrArg (Polynomial.eval 0) h; simp at this
  have h1mX_deg : (1 - Polynomial.X : Polynomial ℝ).natDegree = 1 := by
    have : (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - Polynomial.C 1) := by rw [map_one]; ring
    rw [this, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  have hQquot_deg : Qquot.natDegree = b - 1 := by
    have := Polynomial.natDegree_mul h1mX_ne hQquot_ne
    rw [← hQ_fac, hQdeg, h1mX_deg] at this; omega
  -- Apply Descartes to Hrev(v) = (1 + v)^a * (1 - (a/b) v)^b
  set Hrev : Polynomial ℝ := (1 + Polynomial.X) ^ a *
    (1 - Polynomial.C ((a : ℝ) / (b : ℝ)) * Polynomial.X) ^ b
  have hHrev_coeff : ∀ k : ℕ, Hrev.coeff k =
      if k ≤ d then (Nat.choose d k : ℝ) * (krawtchoukQ a b).eval (k : ℝ) else 0 := by
    set h : Polynomial ℝ := (Polynomial.X + Polynomial.C (b : ℝ)) ^ a * (Polynomial.X - Polynomial.C (a : ℝ)) ^ b
    have hh_deg : h.natDegree ≤ d := by
      dsimp only [h]
      calc ((Polynomial.X + Polynomial.C (b : ℝ)) ^ a * (Polynomial.X - Polynomial.C (a : ℝ)) ^ b).natDegree
          ≤ ((Polynomial.X + Polynomial.C (b : ℝ)) ^ a).natDegree +
            ((Polynomial.X - Polynomial.C (a : ℝ)) ^ b).natDegree := Polynomial.natDegree_mul_le
        _ ≤ a * (Polynomial.X + Polynomial.C (b : ℝ)).natDegree +
            b * (Polynomial.X - Polynomial.C (a : ℝ)).natDegree :=
            Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
        _ = d := by simp only [Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_sub_C, mul_one]; rfl
    set Hs : Polynomial ℝ := Polynomial.C ((b : ℝ) ^ d)⁻¹ * h.comp (Polynomial.C (b : ℝ) * Polynomial.X)
    have hHs_deg : Hs.natDegree ≤ d := by
      dsimp only [Hs]
      calc (Polynomial.C ((b : ℝ) ^ d)⁻¹ * h.comp (Polynomial.C (b : ℝ) * Polynomial.X)).natDegree
          ≤ (h.comp (Polynomial.C (b : ℝ) * Polynomial.X)).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ h.natDegree * (Polynomial.C (b : ℝ) * Polynomial.X).natDegree := Polynomial.natDegree_comp_le
        _ ≤ d * 1 := Nat.mul_le_mul hh_deg (by rw [Polynomial.natDegree_C_mul hb0]; simp)
        _ = d := mul_one d
    have hHrev_eq : Hrev = coeffRev d Hs := by
      suffices hdiff : Hrev - coeffRev d Hs = 0 from sub_eq_zero.mp hdiff
      by_contra hne
      have hfin : (Hrev - coeffRev d Hs).roots.toFinset.card ≤ (Hrev - coeffRev d Hs).natDegree :=
        (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
      let S : Finset ℝ := (Finset.range ((Hrev - coeffRev d Hs).natDegree + 1)).image (fun m : ℕ => (m : ℝ) + 1)
      have hScard : S.card = (Hrev - coeffRev d Hs).natDegree + 1 := by
        rw [Finset.card_image_of_injective _ (fun x y h => by exact_mod_cast add_right_cancel h),
            Finset.card_range]
      have hSsub : S ⊆ (Hrev - coeffRev d Hs).roots.toFinset := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨m, _, rfl⟩ := hx
        have hx0 : (m : ℝ) + 1 ≠ 0 := by positivity
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
        rw [tb_eval_coeffRev hHs_deg hx0]
        dsimp only [Hrev, Hs, h]
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_comp]
        have hpow_d : ((m : ℝ) + 1) ^ d = ((m : ℝ) + 1) ^ a * ((m : ℝ) + 1) ^ b := pow_add _ a b
        have hpow_b : (b : ℝ) ^ d = (b : ℝ) ^ a * (b : ℝ) ^ b := pow_add _ a b
        have hf1 : ((m : ℝ) + 1) ^ a * ((b : ℝ) ^ a)⁻¹ * ((b : ℝ) * ((m : ℝ) + 1)⁻¹ + (b : ℝ)) ^ a =
            (1 + ((m : ℝ) + 1)) ^ a := by
          rw [← inv_pow, ← mul_pow, ← mul_pow]
          congr 1; field_simp [hx0, hb0]
        have hf2 : ((m : ℝ) + 1) ^ b * ((b : ℝ) ^ b)⁻¹ * ((b : ℝ) * ((m : ℝ) + 1)⁻¹ - (a : ℝ)) ^ b =
            (1 - (a : ℝ) / (b : ℝ) * ((m : ℝ) + 1)) ^ b := by
          rw [← inv_pow, ← mul_pow, ← mul_pow]
          congr 1; field_simp [hx0, hb0]
        rw [hpow_d, hpow_b, mul_inv]
        calc (1 + ((m : ℝ) + 1)) ^ a * (1 - (a : ℝ) / (b : ℝ) * ((m : ℝ) + 1)) ^ b
            = (((m : ℝ) + 1) ^ a * ((b : ℝ) ^ a)⁻¹ * ((b : ℝ) * ((m : ℝ) + 1)⁻¹ + (b : ℝ)) ^ a) *
              (((m : ℝ) + 1) ^ b * ((b : ℝ) ^ b)⁻¹ * ((b : ℝ) * ((m : ℝ) + 1)⁻¹ - (a : ℝ)) ^ b) := by
              rw [hf1, hf2]
          _ = ((m : ℝ) + 1) ^ a * ((m : ℝ) + 1) ^ b *
              (((b : ℝ) ^ a)⁻¹ * ((b : ℝ) ^ b)⁻¹ *
                (((b : ℝ) * ((m : ℝ) + 1)⁻¹ + (b : ℝ)) ^ a * ((b : ℝ) * ((m : ℝ) + 1)⁻¹ - (a : ℝ)) ^ b)) := by
              ring
      have hle := Finset.card_le_card hSsub
      omega
    intro k
    rw [hHrev_eq, tb_coeff_coeffRev]
    split_ifs with hkd
    · dsimp only [Hs]
      rw [Polynomial.coeff_C_mul, tb_coeff_comp_C_mul_X]
      have hnk := normCoeff_twoBlock_eq_krawtchouk (by omega : 1 ≤ b) (rfl : a + b = d) hkd
      unfold normCoeff at hnk
      have hch_ne : (Nat.choose d k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
      have hcoeff_h : h.coeff (d - k) = (Nat.choose d k : ℝ) * ((b : ℝ) ^ k * (krawtchoukQ a b).eval (k : ℝ)) := by
        dsimp only [h]; rw [← hnk, mul_div_cancel₀ _ hch_ne]
      rw [hcoeff_h]
      have hp : (b : ℝ) ^ d = (b : ℝ) ^ k * (b : ℝ) ^ (d - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkd]
      rw [hp]
      field_simp [pow_ne_zero k hb0, pow_ne_zero (d - k) hb0]
    · rfl
  have hHrev_ne : Hrev ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    dsimp only [Hrev] at this; simp at this
  have hHrev_deg : Hrev.natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk; rw [hHrev_coeff k, ite_eq_right (by omega)]
  -- Positive root b/a of multiplicity ≥ b
  have hdvd_ba : (Polynomial.X - Polynomial.C ((b : ℝ) / (a : ℝ))) ^ b ∣ Hrev := by
    refine ⟨(1 + Polynomial.X) ^ a * Polynomial.C ((-(a : ℝ) / (b : ℝ)) ^ b), ?_⟩
    dsimp only [Hrev]
    have hlin : (1 - Polynomial.C ((a : ℝ) / (b : ℝ)) * Polynomial.X) =
        Polynomial.C (-(a : ℝ) / (b : ℝ)) * (Polynomial.X - Polynomial.C ((b : ℝ) / (a : ℝ))) := by
      rw [mul_sub, ← map_mul]
      have h1 : -(a : ℝ) / (b : ℝ) * ((b : ℝ) / (a : ℝ)) = -1 := by field_simp [ha0, hb0]
      rw [h1, map_neg, map_one, neg_div, map_neg]
      ring
    rw [hlin, mul_pow, ← map_pow]
    ring
  have hmult_ba : b ≤ Hrev.rootMultiplicity ((b : ℝ) / (a : ℝ)) :=
    (Polynomial.le_rootMultiplicity_iff hHrev_ne).mpr hdvd_ba
  have hpos_ba : 0 < (b : ℝ) / (a : ℝ) :=
    div_pos (by exact_mod_cast (by omega : 0 < b)) (by exact_mod_cast (by omega : 0 < a))
  have hpos_roots_ge : b ≤ (Hrev.roots.filter (fun x : ℝ => 0 < x)).card := by
    have hcount : Multiset.count ((b : ℝ) / (a : ℝ)) (Hrev.roots.filter (fun x : ℝ => 0 < x)) =
        Hrev.rootMultiplicity ((b : ℝ) / (a : ℝ)) := by
      rw [Multiset.count_filter_of_pos hpos_ba, Polynomial.count_roots Hrev]
    calc b ≤ Hrev.rootMultiplicity ((b : ℝ) / (a : ℝ)) := hmult_ba
      _ = Multiset.count ((b : ℝ) / (a : ℝ)) (Hrev.roots.filter (fun x : ℝ => 0 < x)) := hcount.symm
      _ ≤ (Hrev.roots.filter (fun x : ℝ => 0 < x)).card := Multiset.count_le_card _ _
  have hdesc : b ≤ tbPolySignChanges Hrev := hpos_roots_ge.trans (tb_descartes_pos_roots hHrev_ne)
  -- Convert sign changes of Hrev to sign changes of Q on {0, ..., d}
  let idx : List ℕ := (List.range (d + 1)).filter (fun k : ℕ => decide ((krawtchoukQ a b).eval (k : ℝ) ≠ 0))
  have hsc_Q : b ≤ tbSignChangesList (idx.map (fun k : ℕ => (krawtchoukQ a b).eval (k : ℝ))) := by
    rw [tb_polySignChanges_eq_of_ge Hrev hHrev_deg] at hdesc
    have hfilt_eq : (((List.range (d + 1)).map (fun k : ℕ => Hrev.coeff k)).filter (· ≠ 0)) =
        List.zipWith (· * ·) (idx.map (fun k : ℕ => (krawtchoukQ a b).eval (k : ℝ)))
          (idx.map (fun k : ℕ => (Nat.choose d k : ℝ))) := by
      rw [List.filter_map]
      have hpred : (List.range (d + 1)).filter (fun k : ℕ => decide (Hrev.coeff k ≠ 0)) = idx := by
        dsimp only [idx]
        refine List.filter_congr fun k hk => ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
        rw [hHrev_coeff k, ite_eq_left hkd]
        have hch_ne : (Nat.choose d k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
        have hiff := mul_ne_zero_iff_right (a := (krawtchoukQ a b).eval (k : ℝ)) hch_ne
        by_cases h : (krawtchoukQ a b).eval (k : ℝ) ≠ 0
        · simp [h, mul_ne_zero hch_ne h]
        · push Not at h; simp [h]
      change ((List.range (d + 1)).filter (fun k : ℕ => decide (Hrev.coeff k ≠ 0))).map
          (fun k : ℕ => Hrev.coeff k) = _
      rw [hpred]
      have hmap_eq : idx.map (fun k : ℕ => Hrev.coeff k) =
          idx.map (fun k : ℕ => (krawtchoukQ a b).eval (k : ℝ) * (Nat.choose d k : ℝ)) := by
        refine List.map_congr_left fun k hk => ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_mem_filter hk))
        rw [hHrev_coeff k, ite_eq_left hkd, mul_comm]
      rw [hmap_eq]
      suffices ∀ l : List ℕ, l.map (fun k : ℕ => (krawtchoukQ a b).eval (k : ℝ) * (Nat.choose d k : ℝ)) =
          List.zipWith (· * ·) (l.map (fun k : ℕ => (krawtchoukQ a b).eval (k : ℝ)))
            (l.map (fun k : ℕ => (Nat.choose d k : ℝ))) from this idx
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]
    have hw_pos : ∀ x ∈ idx.map (fun k : ℕ => (Nat.choose d k : ℝ)), (0 : ℝ) < x := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_mem_filter hk))
      exact Nat.cast_pos.mpr (Nat.choose_pos hkd)
    rw [hfilt_eq, tbSignChangesList_pos_scale _ _ (by simp) hw_pos] at hdesc
    exact hdesc
  -- Peel off j_0 = 0 (Q(0) > 0), skip 1 (Q(1) = 0), start tail at j_1 = 2 (Q(2) < 0)
  have hd3 : 3 ≤ d := by omega
  have hQ0_ne : (krawtchoukQ a b).eval (0 : ℝ) ≠ 0 := by rw [hQ0]; norm_num
  have hQ2_neg : (krawtchoukQ a b).eval (2 : ℝ) < 0 := by
    rw [hQ2]
    have ha' : (0 : ℝ) < (a : ℝ) := by positivity
    have hb' : (0 : ℝ) < (b : ℝ) := by positivity
    have hd1' : (0 : ℝ) < ((a + b : ℕ) : ℝ) - 1 := by
      have : (3 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hd3
      linarith
    have hpos : 0 < (a : ℝ) / ((b : ℝ) * (((a + b : ℕ) : ℝ) - 1)) := div_pos ha' (mul_pos hb' hd1')
    linarith
  have hQ2_ne : (krawtchoukQ a b).eval (2 : ℝ) ≠ 0 := hQ2_neg.ne
  let restIdx : List ℕ := ((List.range (d - 2)).map (fun i : ℕ => i + 3)).filter
    (fun k : ℕ => decide ((krawtchoukQ a b).eval (k : ℝ) ≠ 0))
  have hrange_split : List.range (d + 1) = 0 :: 1 :: 2 :: (List.range (d - 2)).map (fun i : ℕ => i + 3) := by
    have h1 : d + 1 = 3 + (d - 2) := by omega
    rw [h1, List.range_add]
    have h3 : List.range 3 = [0, 1, 2] := by decide
    rw [h3]
    simp only [List.cons_append, List.nil_append]
    congr 3
    refine List.map_congr_left fun i _ => by omega
  have hidx_eq : idx = 0 :: 2 :: restIdx := by
    dsimp only [idx, restIdx]
    rw [hrange_split, List.filter_cons, List.filter_cons, List.filter_cons]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, decide_eq_true_eq, hQ1]
    rw [ite_eq_left hQ0_ne, ite_eq_right (by norm_num), ite_eq_left hQ2_ne]
  let tailIdx : List ℕ := 2 :: restIdx
  have htail_sc : b - 1 ≤ tbSignChangesList (tailIdx.map (fun k : ℕ => (krawtchoukQ a b).eval (k : ℝ))) := by
    rw [hidx_eq] at hsc_Q
    simp only [List.map_cons, tbSignChangesList, Nat.cast_zero, Nat.cast_ofNat] at hsc_Q
    have h02 : (krawtchoukQ a b).eval 0 * (krawtchoukQ a b).eval 2 < 0 := by rw [hQ0, one_mul]; exact hQ2_neg
    rw [ite_eq_left h02] at hsc_Q
    change b ≤ 1 + tbSignChangesList (tailIdx.map (fun k : ℕ => (krawtchoukQ a b).eval (k : ℝ))) at hsc_Q
    omega
  have htail_sorted : tailIdx.Pairwise (· < ·) := by
    have hrange_pw : (List.range (d + 1)).Pairwise (· < ·) := List.pairwise_lt_range
    have hidx_pw : idx.Pairwise (· < ·) := hrange_pw.filter _
    rw [hidx_eq] at hidx_pw
    exact (List.pairwise_cons.mp hidx_pw).2
  have htail_bounds : ∀ k ∈ tailIdx, 2 ≤ k ∧ k ≤ d := by
    intro k hk
    dsimp only [tailIdx, restIdx] at hk
    rcases List.mem_cons.mp hk with rfl | hrest
    · exact ⟨le_rfl, by omega⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hrest)
      have hilt : i < d - 2 := List.mem_range.mp hi
      omega
  -- Extract one root of Qquot in each sign-change interval (j_i, j_{i+1}) ⊂ (2, d)
  -- with lower bound > head of list so inserted root is strictly < all tail roots
  have hex_roots_strict : ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ k ∈ L, 2 ≤ k ∧ k ≤ d) →
      ∃ S : Finset ℝ,
        tbSignChangesList (L.map (fun k : ℕ => (krawtchoukQ a b).eval (k : ℝ))) ≤ S.card ∧
        (∀ x ∈ S, Qquot.eval x = 0 ∧
          (match L with | [] => True | h :: _ => (h : ℝ) < x) ∧ x < (d : ℝ)) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      exact ⟨∅, by simp [tbSignChangesList], by simp⟩
    | cons u rest ih =>
      intro hpw hbd
      cases rest with
      | nil =>
        exact ⟨∅, by simp [tbSignChangesList], by simp⟩
      | cons v tail =>
        have hpw_tail : (v :: tail).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
        have huv : u < v := (List.pairwise_cons.mp hpw).1 v (by simp)
        have huvR : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv
        have hu_bd : 2 ≤ u ∧ u ≤ d := hbd u (by simp)
        have hv_bd : 2 ≤ v ∧ v ≤ d := hbd v (by simp)
        have hbd_tail : ∀ k ∈ v :: tail, 2 ≤ k ∧ k ≤ d := fun k hk => hbd k (List.mem_cons_of_mem u hk)
        obtain ⟨S_tail, hS_card, hS_prop⟩ := ih hpw_tail hbd_tail
        simp only [List.map_cons, tbSignChangesList]
        by_cases hchg : (krawtchoukQ a b).eval (u : ℝ) * (krawtchoukQ a b).eval (v : ℝ) < 0
        · rw [ite_eq_left hchg]
          have h1u : 1 - (u : ℝ) < 0 := by
            have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_bd.1
            linarith
          have h1v : 1 - (v : ℝ) < 0 := by
            have : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_bd.1
            linarith
          have hQquot_opp : Qquot.eval (u : ℝ) * Qquot.eval (v : ℝ) < 0 := by
            have hQu := congrArg (Polynomial.eval (u : ℝ)) hQ_fac
            have hQv := congrArg (Polynomial.eval (v : ℝ)) hQ_fac
            simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X] at hQu hQv
            rw [hQu, hQv] at hchg
            have hfac' : (1 - (u : ℝ)) * Qquot.eval (u : ℝ) * ((1 - (v : ℝ)) * Qquot.eval (v : ℝ)) =
                ((1 - (u : ℝ)) * (1 - (v : ℝ))) * (Qquot.eval (u : ℝ) * Qquot.eval (v : ℝ)) := by ring
            rw [hfac'] at hchg
            have hpos_den : 0 < (1 - (u : ℝ)) * (1 - (v : ℝ)) := mul_pos_of_neg_of_neg h1u h1v
            nlinarith
          have hex_c : ∃ c : ℝ, (u : ℝ) < c ∧ c < (v : ℝ) ∧ Qquot.eval c = 0 := by
            have hmem : (0 : ℝ) ∈ Set.Icc (min (Qquot.eval (u : ℝ)) (Qquot.eval (v : ℝ)))
                (max (Qquot.eval (u : ℝ)) (Qquot.eval (v : ℝ))) := by
              constructor
              · rw [min_le_iff]; by_contra h; push Not at h; nlinarith
              · rw [le_max_iff]; by_contra h; push Not at h; nlinarith
            have hne_u : Qquot.eval (u : ℝ) ≠ 0 := fun h => by rw [h, zero_mul] at hQquot_opp; exact lt_irrefl 0 hQquot_opp
            have hne_v : Qquot.eval (v : ℝ) ≠ 0 := fun h => by rw [h, mul_zero] at hQquot_opp; exact lt_irrefl 0 hQquot_opp
            obtain ⟨c, ⟨hcu, hcv⟩, hc0⟩ : ∃ c ∈ Set.Icc (u : ℝ) (v : ℝ), Qquot.eval c = 0 := by
              by_cases hlt : Qquot.eval (u : ℝ) ≤ Qquot.eval (v : ℝ)
              · exact intermediate_value_Icc huvR.le Qquot.continuous.continuousOn
                  (by rw [min_eq_left hlt, max_eq_right hlt] at hmem; exact hmem)
              · push Not at hlt
                exact intermediate_value_Icc' huvR.le Qquot.continuous.continuousOn
                  (by rw [min_eq_right hlt.le, max_eq_left hlt.le] at hmem; exact hmem)
            refine ⟨c, lt_of_le_of_ne hcu (fun h => hne_u (h ▸ hc0)),
              lt_of_le_of_ne hcv (fun h => hne_v (h.symm ▸ hc0)), hc0⟩
          obtain ⟨c, hcu, hcv, hc0⟩ := hex_c
          have hc_not_mem : c ∉ S_tail := by
            intro hmem
            have hgt := (hS_prop c hmem).2.1
            linarith
          refine ⟨insert c S_tail, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hc_not_mem]
            rw [List.map_cons] at hS_card
            omega
          · intro x hx
            rw [Finset.mem_insert] at hx
            rcases hx with rfl | hx_tail
            · refine ⟨hc0, hcu, ?_⟩
              have hv_le : (v : ℝ) ≤ (d : ℝ) := by exact_mod_cast hv_bd.2
              linarith
            · obtain ⟨h1, h2, h3⟩ := hS_prop x hx_tail
              exact ⟨h1, lt_trans huvR h2, h3⟩
        · rw [ite_eq_right hchg, zero_add]
          rw [List.map_cons] at hS_card
          refine ⟨S_tail, hS_card, fun x hx => ?_⟩
          obtain ⟨h1, h2, h3⟩ := hS_prop x hx
          exact ⟨h1, lt_trans huvR h2, h3⟩
  obtain ⟨C_roots, hC_ge, hC_prop⟩ := hex_roots_strict tailIdx htail_sorted htail_bounds
  have hC_sub : C_roots.val ≤ Qquot.roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ C_roots
    · rw [Multiset.count_eq_one_of_mem C_roots.nodup hx]
      exact Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hQquot_ne).mpr (hC_prop x hx).1)
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  have hC_card : C_roots.card = b - 1 := by
    have hle1 : C_roots.val.card ≤ Qquot.roots.card := Multiset.card_le_card hC_sub
    have hle2 : Qquot.roots.card ≤ b - 1 := hQquot_deg ▸ Polynomial.card_roots' Qquot
    have hge1 : b - 1 ≤ C_roots.card := htail_sc.trans hC_ge
    simp only [Finset.card_def] at hge1 ⊢
    omega
  have hQquot_roots : Qquot.roots = C_roots.val := by
    have hle2 : Qquot.roots.card ≤ C_roots.val.card := by
      have h1 : Qquot.roots.card ≤ b - 1 := hQquot_deg ▸ Polynomial.card_roots' Qquot
      change Qquot.roots.card ≤ C_roots.card
      omega
    exact (Multiset.eq_of_le_of_card_le hC_sub hle2).symm
  have hQquot_splits : Qquot.Splits := by
    rw [Polynomial.splits_iff_card_roots, hQquot_roots, hQquot_deg]
    exact hC_card
  let cs : List ℝ := C_roots.toList
  have hcs_len : cs.length = b - 1 := by simp [cs, hC_card]
  have hcs_bd : ∀ c ∈ cs, 2 < c ∧ c < (d : ℝ) := by
    intro c hc
    have hmem : c ∈ C_roots := Finset.mem_toList.mp hc
    obtain ⟨_, h2, hd'⟩ := hC_prop c hmem
    exact ⟨by simpa [tailIdx] using h2, hd'⟩
  have hQquot_prod : Qquot = Polynomial.C Qquot.leadingCoeff * (cs.map (fun c => Polynomial.X - Polynomial.C c)).prod := by
    have hfac := hQquot_splits.eq_prod_roots
    conv_lhs => rw [hfac, hQquot_roots]
    congr 1
    have hcoe : (cs : Multiset ℝ) = C_roots.val := Finset.coe_toList C_roots
    rw [← hcoe]
    simp
  refine ⟨Qquot.leadingCoeff, cs, Polynomial.leadingCoeff_ne_zero.mpr hQquot_ne, hcs_len, hcs_bd, ?_⟩
  conv_lhs => rw [hQ_fac, hQquot_prod]

private noncomputable def eulerShift (c : ℝ) (f : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.X * f.derivative - Polynomial.C c * f

private lemma coeff_eulerShift (c : ℝ) (f : Polynomial ℝ) (k : ℕ) :
    (eulerShift c f).coeff k = ((k : ℝ) - c) * f.coeff k := by
  unfold eulerShift
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  cases k with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast; ring

private lemma coeff_foldl_eulerShift (cs : List ℝ) (f : Polynomial ℝ) (k : ℕ) :
    (cs.foldl (fun acc c => eulerShift c acc) f).coeff k =
      ((cs.map (fun c => Polynomial.X - Polynomial.C c)).prod).eval (k : ℝ) * f.coeff k := by
  induction cs generalizing f with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [ih (eulerShift c f), coeff_eulerShift]
    ring

private lemma euler_rolle_between {H : Polynomial ℝ} {c a b : ℝ} (ha_pos : 0 < a) (hab : a < b)
    (ha : H.eval a = 0) (hb : H.eval b = 0) :
    ∃ v : ℝ, a < v ∧ v < b ∧ (eulerShift c H).eval v = 0 := by
  let φ : ℝ → ℝ := fun x => x ^ (-c) * H.eval x
  have hcont : ContinuousOn φ (Set.Icc a b) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    exact ((Real.continuousAt_rpow_const x (-c) (Or.inl hx_pos.ne')).mul
      H.continuous.continuousAt).continuousWithinAt
  have hφ_eq : φ a = φ b := by simp [φ, ha, hb]
  obtain ⟨v, ⟨hav, hvb⟩, hv_der⟩ := exists_deriv_eq_zero hab hcont hφ_eq
  have hv_pos : 0 < v := lt_trans ha_pos hav
  have hhd : HasDerivAt φ ((-c) * v ^ (-c - 1) * H.eval v + v ^ (-c) * H.derivative.eval v) v :=
    (Real.hasDerivAt_rpow_const (p := -c) (Or.inl hv_pos.ne')).mul (H.hasDerivAt v)
  rw [hhd.deriv] at hv_der
  have hrpow : v ^ (-c) = v ^ (-c - 1) * v := by
    calc v ^ (-c) = v ^ ((-c - 1) + (1 : ℝ)) := by ring_nf
      _ = v ^ (-c - 1) * v ^ (1 : ℝ) := Real.rpow_add hv_pos _ _
      _ = v ^ (-c - 1) * v := by rw [Real.rpow_one]
  rw [hrpow] at hv_der
  have hfac : (-c) * v ^ (-c - 1) * H.eval v + v ^ (-c - 1) * v * H.derivative.eval v =
      v ^ (-c - 1) * (eulerShift c H).eval v := by
    unfold eulerShift
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    ring
  rw [hfac] at hv_der
  have hpow_pos : 0 < v ^ (-c - 1) := Real.rpow_pos_of_pos hv_pos _
  exact ⟨v, hav, hvb, (mul_eq_zero.mp hv_der).resolve_left hpow_pos.ne'⟩

private lemma euler_rolle_step {H : Polynomial ℝ} {c L U : ℝ} (hL_pos : 0 < L)
    (S : Finset ℝ) (hS_card : 2 ≤ S.card)
    (hS : ∀ x ∈ S, H.eval x = 0 ∧ L ≤ x ∧ x ≤ U) :
    ∃ S' : Finset ℝ,
      S'.card = S.card - 1 ∧
      (∀ y ∈ S', (eulerShift c H).eval y = 0 ∧ L < y ∧ y < U) := by
  classical
  let xs : List ℝ := S.sort (· ≤ ·)
  have hxs_len : xs.length = S.card := Finset.length_sort (· ≤ ·)
  have hxs_sorted : xs.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort S (· ≤ ·)
    have hnd := S.sort_nodup (· ≤ ·)
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have h1 := List.pairwise_iff_getElem.mp hle a b ha hb hab
    refine lt_of_le_of_ne h1 fun heq => ?_
    have hne : a ≠ b := by omega
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hfin : (⟨a, ha⟩ : Fin xs.length) = ⟨b, hb⟩ := hinj heq
    exact hne (congrArg Fin.val hfin)
  have hxs_mem : ∀ x, x ∈ xs ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
  let yfun : Fin (S.card - 1) → ℝ := fun i =>
    have hi1 : i.val < xs.length := by omega
    have hi2 : i.val + 1 < xs.length := by omega
    have hlt : xs[i.val] < xs[i.val + 1] :=
      List.pairwise_iff_getElem.mp hxs_sorted i.val (i.val + 1) hi1 hi2 (by omega)
    have ha_prop := hS xs[i.val] ((hxs_mem _).mp (List.getElem_mem hi1))
    have hb_prop := hS xs[i.val + 1] ((hxs_mem _).mp (List.getElem_mem hi2))
    Classical.choose (euler_rolle_between (c := c) (lt_of_lt_of_le hL_pos ha_prop.2.1) hlt ha_prop.1 hb_prop.1)
  have hy_spec : ∀ i : Fin (S.card - 1),
      have hi1 : i.val < xs.length := by omega
      have hi2 : i.val + 1 < xs.length := by omega
      xs[i.val] < yfun i ∧ yfun i < xs[i.val + 1] ∧ (eulerShift c H).eval (yfun i) = 0 := fun i => by
    have hi1 : i.val < xs.length := by omega
    have hi2 : i.val + 1 < xs.length := by omega
    have hlt : xs[i.val] < xs[i.val + 1] :=
      List.pairwise_iff_getElem.mp hxs_sorted i.val (i.val + 1) hi1 hi2 (by omega)
    have ha_prop := hS xs[i.val] ((hxs_mem _).mp (List.getElem_mem hi1))
    have hb_prop := hS xs[i.val + 1] ((hxs_mem _).mp (List.getElem_mem hi2))
    exact Classical.choose_spec
      (euler_rolle_between (c := c) (lt_of_lt_of_le hL_pos ha_prop.2.1) hlt ha_prop.1 hb_prop.1)
  have hy_mono : StrictMono yfun := by
    intro i j hij
    have hi2 : i.val + 1 < xs.length := by omega
    have hj1 : j.val < xs.length := by omega
    have h1 := (hy_spec i).2.1
    have h2 := (hy_spec j).1
    have hle : xs[i.val + 1] ≤ xs[j.val] := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hij) with heq | hlt'
      · exact le_of_eq (by congr 1)
      · exact le_of_lt (List.pairwise_iff_getElem.mp hxs_sorted (i.val + 1) j.val hi2 hj1 hlt')
    linarith
  refine ⟨Finset.univ.image yfun, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hy_mono.injective, Finset.card_fin]
  · intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨i, _, rfl⟩ := hy
    have hi1 : i.val < xs.length := by omega
    have hi2 : i.val + 1 < xs.length := by omega
    have h1 := (hy_spec i).1
    have h2 := (hy_spec i).2.1
    have h3 := (hy_spec i).2.2
    have ha_bd := (hS xs[i.val] ((hxs_mem _).mp (List.getElem_mem hi1))).2
    have hb_bd := (hS xs[i.val + 1] ((hxs_mem _).mp (List.getElem_mem hi2))).2
    exact ⟨h3, lt_of_le_of_lt ha_bd.1 h1, lt_of_lt_of_le h2 hb_bd.2⟩

private lemma euler_rolle_foldl (cs : List ℝ) (hcs_ne : cs ≠ [])
    {H : Polynomial ℝ} {L U : ℝ} (hL_pos : 0 < L)
    (S : Finset ℝ) (hS_card : cs.length + 1 ≤ S.card)
    (hS : ∀ x ∈ S, H.eval x = 0 ∧ L ≤ x ∧ x ≤ U) :
    ∃ S' : Finset ℝ,
      S'.card = S.card - cs.length ∧
      (∀ y ∈ S', (cs.foldl (fun acc c => eulerShift c acc) H).eval y = 0 ∧ L < y ∧ y < U) := by
  induction cs generalizing H S with
  | nil => exact absurd rfl hcs_ne
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [List.length_singleton, List.foldl_cons, List.foldl_nil] at hS_card ⊢
      exact euler_rolle_step hL_pos S hS_card hS
    | cons c' tail =>
      simp only [List.length_cons, List.foldl_cons] at hS_card ⊢
      obtain ⟨S1, hS1_card, hS1_prop⟩ := euler_rolle_step (c := c) hL_pos S (by omega) hS
      obtain ⟨S', hS'_card, hS'_prop⟩ := ih (List.cons_ne_nil c' tail) S1
        (by simp [hS1_card]; omega)
        (fun y hy => ⟨(hS1_prop y hy).1, (hS1_prop y hy).2.1.le, (hS1_prop y hy).2.2.le⟩)
      refine ⟨S', ?_, hS'_prop⟩
      simp only [List.length_cons] at hS'_card ⊢
      omega

private lemma prod_X_sub_coeff_top {m : ℕ} (r : Fin m → ℝ) :
    (∏ i : Fin m, (Polynomial.X - Polynomial.C (r i))).Monic ∧
    (∏ i : Fin m, (Polynomial.X - Polynomial.C (r i))).natDegree = m ∧
    (∏ i : Fin m, (Polynomial.X - Polynomial.C (r i))).coeff (m - 1) =
      if m = 0 then 1 else -(∑ i : Fin m, r i) := by
  have hmon : (∏ i : Fin m, (Polynomial.X - Polynomial.C (r i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hdeg : (∏ i : Fin m, (Polynomial.X - Polynomial.C (r i))).natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp
  refine ⟨hmon, hdeg, ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    set P' : Polynomial ℝ := ∏ i : Fin m, (Polynomial.X - Polynomial.C (r i.castSucc))
    have hP'mon : P'.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hP'deg : P'.natDegree = m := by
      dsimp only [P']
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp
    have hP'c := ih (fun i => r i.castSucc) hP'mon hP'deg
    cases m with
    | zero =>
      dsimp only [P']
      simp
    | succ m' =>
      rw [Polynomial.coeff_mul_X_sub_C]
      have htop : P'.coeff (m' + 1) = 1 := by rw [← hP'deg]; exact hP'mon.leadingCoeff
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hP'c
      rw [hP'c, htop]
      ring

private lemma g_basic_props {d : ℕ} (hd : 2 ≤ d)
    (r : Fin (d - 1) → ℝ) (hr_pos : ∀ i, 0 < r i) :
    let g := (Polynomial.X + Polynomial.C (∑ i, r i)) * ∏ i, (Polynomial.X - Polynomial.C (r i))
    g.Monic ∧ g.natDegree = d ∧ g.coeff (d - 1) = 0 ∧ g.eval 0 ≠ 0 := by
  intro g
  set S : ℝ := ∑ i : Fin (d - 1), r i
  set P : Polynomial ℝ := ∏ i : Fin (d - 1), (Polynomial.X - Polynomial.C (r i))
  obtain ⟨hPmon, hPdeg, hPc⟩ := prod_X_sub_coeff_top r
  have hg_mon : g.Monic := (Polynomial.monic_X_add_C S).mul hPmon
  have hg_deg : g.natDegree = d := by
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_add_C S).ne_zero hPmon.ne_zero,
        Polynomial.natDegree_X_add_C, hPdeg]
    omega
  have hg_c1 : g.coeff (d - 1) = 0 := by
    dsimp only [g]
    have hmul : (Polynomial.X + Polynomial.C S) * P = P * (Polynomial.X - Polynomial.C (-S)) := by
      rw [map_neg, sub_neg_eq_add, mul_comm]
    rw [hmul]
    have hsub : d - 1 = (d - 2) + 1 := by omega
    rw [hsub, Polynomial.coeff_mul_X_sub_C]
    have htop : P.coeff (d - 1) = 1 := by rw [← hPdeg]; exact hPmon.leadingCoeff
    rw [← hsub, htop]
    have hd1_ne : d - 1 ≠ 0 := by omega
    rw [ite_eq_right hd1_ne] at hPc
    have hsub2 : d - 1 - 1 = d - 2 := by omega
    rw [hsub2] at hPc
    rw [hPc]; ring
  have hg_0 : g.eval 0 ≠ 0 := by
    dsimp only [g]
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        zero_add, Polynomial.eval_prod]
    have hS_pos : 0 < S :=
      Finset.sum_pos (fun i _ => hr_pos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    apply mul_ne_zero hS_pos.ne'
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_ne_zero]
    exact (hr_pos i).ne'
  exact ⟨hg_mon, hg_deg, hg_c1, hg_0⟩

private lemma TgOp_twoBlock_b1 {d : ℕ} (hd : 2 ≤ d)
    (g : Polynomial ℝ) (hg_deg : g.natDegree ≤ d) (hg_c1 : g.coeff (d - 1) = 0) :
    TgOp d d g ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ (d - 1) *
      (Polynomial.X - Polynomial.C ((d - 1 : ℕ) : ℝ)) ^ 1) = g := by
  ext m
  rw [tb_coeff_TgOp]
  by_cases hmd : m ≤ d
  · by_cases hm1 : d - m = 1
    · rw [ite_eq_right (fun h => h.2 hm1)]
      have hmeq : m = d - 1 := by omega
      rw [hmeq, hg_c1]
    · rw [ite_eq_left ⟨hmd, hm1⟩]
      have hnk := normCoeff_twoBlock_eq_krawtchouk (a := d - 1) (b := 1) le_rfl (by omega : d - 1 + 1 = d)
        (by omega : d - m ≤ d)
      have hQ1 : ∀ k : ℕ, (krawtchoukQ (d - 1) 1).eval (k : ℝ) = 1 - (k : ℝ) := by
        intro k
        unfold krawtchoukQ
        rw [Polynomial.eval_finsetSum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, fallingPoly_eval_nat,
          Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero,
          Nat.descFactorial_zero, Nat.choose_one_right, pow_one, Nat.descFactorial_one, div_one]
        have hd_eq : d - 1 + 1 = d := by omega
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hfd_ne : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
        have hf1 : (Nat.factorial d : ℝ) = (d : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
          have hnat : Nat.factorial d = d * Nat.factorial (d - 1) := by
            conv_lhs => rw [← hd_eq, Nat.factorial_succ]
            rw [hd_eq]
          exact_mod_cast hnat
        have hfd1_ne : (Nat.factorial (d - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
        rw [hd_eq, div_self hfd_ne, hf1]
        field_simp [hd0, hfd1_ne]
        ring
      have hnorm_eq : normCoeff d ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ (d - 1) *
          (Polynomial.X - Polynomial.C ((d - 1 : ℕ) : ℝ)) ^ 1) (d - m) = 1 - ((d - m : ℕ) : ℝ) := by
        rw [Nat.cast_one] at hnk
        rw [hnk, one_pow, one_mul, hQ1]
      rw [hnorm_eq]
      unfold normCoeff
      have hch_ne : (Nat.choose d (d - m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hden_ne : 1 - ((d - m : ℕ) : ℝ) ≠ 0 := by
        intro h0
        have : ((d - m : ℕ) : ℝ) = 1 := by linarith
        exact hm1 (by exact_mod_cast this)
      rw [Nat.sub_sub_self hmd]
      field_simp [hch_ne, hden_ne]
  · rw [ite_eq_right (fun h => hmd h.1)]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma twoblock_pos_roots_core
    {d a b : ℕ} (hd : 2 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = d)
    (r : Fin (d - 1) → ℝ) (hr_anti : StrictAnti r) (hr_pos : ∀ i, 0 < r i) :
    let g := (Polynomial.X + Polynomial.C (∑ i, r i)) * ∏ i, (Polynomial.X - Polynomial.C (r i))
    let P := TgOp d d g ((Polynomial.X + Polynomial.C (b : ℝ)) ^ a *
      (Polynomial.X - Polynomial.C (a : ℝ)) ^ b)
    P.natDegree = d ∧ P.eval 0 ≠ 0 ∧
    ∃ S_pos : Finset ℝ,
      S_pos.card = a ∧
      (∀ x ∈ S_pos, P.eval x = 0 ∧ 0 < x) ∧
      (2 ≤ b → ∀ x ∈ S_pos, (∃ i, (b : ℝ) * r i < x) ∧ (∃ i, x < (b : ℝ) * r i)) ∧
      (b = 1 → ∀ x, x ∈ S_pos ↔ ∃ i, x = r i) := by
  classical
  intro g P
  obtain ⟨hg_mon, hg_deg, hg_c1, hg_0⟩ := g_basic_props hd r hr_pos
  set h : Polynomial ℝ := (Polynomial.X + Polynomial.C (b : ℝ)) ^ a *
    (Polynomial.X - Polynomial.C (a : ℝ)) ^ b
  have hh_mon : h.Monic := ((Polynomial.monic_X_add_C _).pow a).mul ((Polynomial.monic_X_sub_C _).pow b)
  have hh_deg : h.natDegree = d := by
    dsimp only [h]
    rw [Polynomial.natDegree_mul ((Polynomial.monic_X_add_C _).pow a).ne_zero
          ((Polynomial.monic_X_sub_C _).pow b).ne_zero,
        Polynomial.natDegree_pow, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_sub_C]
    omega
  have hh_0 : h.eval 0 ≠ 0 := by
    dsimp only [h]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_add, zero_sub]
    exact mul_ne_zero (pow_ne_zero a (Nat.cast_ne_zero.mpr (by omega)))
      (pow_ne_zero b (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))))
  have hP_deg : P.natDegree = d := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm; dsimp only [P]; rw [tb_coeff_TgOp, ite_eq_right (fun h => by omega)]
    · apply Polynomial.le_natDegree_of_ne_zero
      dsimp only [P]
      rw [tb_coeff_TgOp, ite_eq_left ⟨le_rfl, by omega⟩]
      unfold normCoeff
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, sub_zero,
        div_one, one_mul, Nat.sub_zero]
      have hg_lc : g.coeff d = 1 := by rw [← hg_deg]; exact hg_mon.leadingCoeff
      have hh_lc : h.coeff d = 1 := by rw [← hh_deg]; exact hh_mon.leadingCoeff
      change g.coeff d * h.coeff d ≠ 0
      rw [hg_lc, hh_lc]; norm_num
  have hP_0 : P.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [P]
    rw [tb_coeff_TgOp, ite_eq_left ⟨Nat.zero_le d, by omega⟩]
    unfold normCoeff
    simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul, div_one,
      Polynomial.coeff_zero_eq_eval_zero]
    have hd1 : 1 - (d : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    exact div_ne_zero (mul_ne_zero hg_0 hh_0) hd1
  refine ⟨hP_deg, hP_0, ?_⟩
  by_cases hb1 : b = 1
  · -- Case b = 1: P = g, positive roots are exact {r i}
    subst hb1
    have ha_eq : a = d - 1 := by omega
    have hP_eq_g : P = g := by
      dsimp only [P]
      rw [ha_eq, Nat.cast_one]
      exact TgOp_twoBlock_b1 hd g (le_of_eq hg_deg) hg_c1
    refine ⟨Finset.univ.image r, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hr_anti.injective, Finset.card_fin]; omega
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      refine ⟨?_, hr_pos i⟩
      rw [hP_eq_g]
      dsimp only [g]
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hz : (∏ j : Fin (d - 1), (Polynomial.X - Polynomial.C (r j)).eval (r i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [hz, mul_zero]
    · intro h2; omega
    · intro _ x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, eq_comm]
  · -- Case 2 ≤ b: Krawtchouk–Descartes–Euler–Rolle
    have hb2 : 2 ≤ b := by omega
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd3 : 3 ≤ d := by omega
    obtain ⟨C_ab, cs, hCab_ne, hcs_len, hcs_bd, hQ_fac⟩ := twoBlock_krawtchouk_factor ha hb2
    set Phat : Polynomial ℝ := Polynomial.C ((b : ℝ) ^ d)⁻¹ * coeffRev d (P.comp (Polynomial.C (b : ℝ) * Polynomial.X))
    have hPhat_eq : Phat = Polynomial.C C_ab * cs.foldl (fun acc c => eulerShift c acc) (coeffRev d g) := by
      ext k
      dsimp only [Phat]
      rw [Polynomial.coeff_C_mul, tb_coeff_coeffRev, Polynomial.coeff_C_mul, coeff_foldl_eulerShift,
          tb_coeff_coeffRev]
      split_ifs with hkd
      · rw [tb_coeff_comp_C_mul_X]
        dsimp only [P]
        rw [tb_coeff_TgOp]
        have hsub : d - (d - k) = k := Nat.sub_sub_self hkd
        by_cases hk1 : k = 1
        · subst hk1
          rw [ite_eq_right (fun h => h.2 hsub), zero_mul, mul_zero, hg_c1, mul_zero, mul_zero]
        · rw [ite_eq_left ⟨by omega, by omega⟩, hsub]
          have hnk := normCoeff_twoBlock_eq_krawtchouk (by omega : 1 ≤ b) hab hkd
          rw [hnk]
          have hQk := congrArg (Polynomial.eval (k : ℝ)) hQ_fac
          simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
            Polynomial.eval_X, Polynomial.eval_C] at hQk
          rw [hQk]
          unfold normCoeff
          have hch_ne : (Nat.choose d k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
          have hk1_ne : 1 - (k : ℝ) ≠ 0 := by
            intro h0; exact hk1 (by exact_mod_cast (by linarith : (k : ℝ) = 1))
          have hpow : (b : ℝ) ^ d = (b : ℝ) ^ k * (b : ℝ) ^ (d - k) := by
            rw [← pow_add, Nat.add_sub_of_le hkd]
          rw [hpow]
          field_simp [hch_ne, hk1_ne, pow_ne_zero k hb0, pow_ne_zero (d - k) hb0]
      · simp
    -- Start Euler-Rolle from the d - 1 strictly distinct positive roots {1 / r i} of coeffRev d g
    let iMax : Fin (d - 1) := ⟨0, by omega⟩
    let iMin : Fin (d - 1) := ⟨d - 2, by omega⟩
    let L : ℝ := (r iMax)⁻¹
    let U : ℝ := (r iMin)⁻¹
    have hL_pos : 0 < L := inv_pos.mpr (hr_pos iMax)
    let S0 : Finset ℝ := Finset.univ.image (fun i : Fin (d - 1) => (r i)⁻¹)
    have hS0_card : S0.card = d - 1 := by
      have hinj : Function.Injective (fun i : Fin (d - 1) => (r i)⁻¹) :=
        inv_injective.comp hr_anti.injective
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hS0_prop : ∀ v ∈ S0, (coeffRev d g).eval v = 0 ∧ L ≤ v ∧ v ≤ U := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨i, _, rfl⟩ := hv
      refine ⟨?_, ?_, ?_⟩
      · rw [tb_eval_coeffRev (le_of_eq hg_deg) (inv_ne_zero (hr_pos i).ne'), inv_inv]
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        have hz : (∏ j : Fin (d - 1), (Polynomial.X - Polynomial.C (r j)).eval (r i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
        rw [hz, mul_zero, mul_zero]
      · dsimp only [L]
        rw [inv_le_inv₀ (hr_pos iMax) (hr_pos i)]
        rcases eq_or_lt_of_le (Nat.zero_le i.val) with h0 | hpos
        · exact le_of_eq (congrArg r (Fin.ext h0.symm))
        · exact (hr_anti hpos).le
      · dsimp only [U]
        rw [inv_le_inv₀ (hr_pos i) (hr_pos iMin)]
        rcases eq_or_lt_of_le (by omega : i.val ≤ d - 2) with hmax | hlt
        · exact le_of_eq (congrArg r (Fin.ext hmax.symm))
        · exact (hr_anti hlt).le
    have hcs_ne : cs ≠ [] := by intro h; rw [h] at hcs_len; simp at hcs_len; omega
    obtain ⟨S_fin, hS_fin_card, hS_fin_prop⟩ := euler_rolle_foldl cs hcs_ne hL_pos S0
      (by omega) hS0_prop
    -- Map v ↦ b / v to obtain a strictly distinct positive roots of P strictly in (b * r iMin, b * r iMax)
    let S_pos : Finset ℝ := S_fin.image (fun v => (b : ℝ) / v)
    have hS_pos_card : S_pos.card = a := by
      have hinj : Set.InjOn (fun v : ℝ => (b : ℝ) / v) (S_fin : Set ℝ) := by
        intro u hu v hv heq
        have hu_pos : 0 < u := lt_trans hL_pos (hS_fin_prop u hu).2.1
        have hv_pos : 0 < v := lt_trans hL_pos (hS_fin_prop v hv).2.1
        have h1 : (b : ℝ) / u = (b : ℝ) / v := heq
        field_simp [hu_pos.ne', hv_pos.ne'] at h1
        exact h1.symm
      rw [Finset.card_image_of_injOn hinj, hS_fin_card, hS0_card, hcs_len]
      omega
    have hPcomp_deg : (P.comp (Polynomial.C (b : ℝ) * Polynomial.X)).natDegree ≤ d := by
      calc (P.comp (Polynomial.C (b : ℝ) * Polynomial.X)).natDegree
          ≤ P.natDegree * (Polynomial.C (b : ℝ) * Polynomial.X).natDegree := Polynomial.natDegree_comp_le
        _ ≤ d * 1 := Nat.mul_le_mul (le_of_eq hP_deg) (by rw [Polynomial.natDegree_C_mul hb0]; simp)
        _ = d := mul_one d
    refine ⟨S_pos, hS_pos_card, ?_, ?_, fun h1 => by omega⟩
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨hfold0, hLv, hvU⟩ := hS_fin_prop v hv
      have hv_pos : 0 < v := lt_trans hL_pos hLv
      have hPhat0 : Phat.eval v = 0 := by
        rw [hPhat_eq, Polynomial.eval_mul, Polynomial.eval_C, hfold0, mul_zero]
      dsimp only [Phat] at hPhat0
      rw [Polynomial.eval_mul, Polynomial.eval_C, tb_eval_coeffRev hPcomp_deg hv_pos.ne',
          Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hPhat0
      have hcoef_ne : ((b : ℝ) ^ d)⁻¹ * v ^ d ≠ 0 :=
        mul_ne_zero (inv_ne_zero (pow_ne_zero d hb0)) (pow_ne_zero d hv_pos.ne')
      have hP0' : P.eval ((b : ℝ) * v⁻¹) = 0 := by
        have hmul' : ((b : ℝ) ^ d)⁻¹ * (v ^ d * P.eval ((b : ℝ) * v⁻¹)) =
            (((b : ℝ) ^ d)⁻¹ * v ^ d) * P.eval ((b : ℝ) * v⁻¹) := by ring
        rw [hmul'] at hPhat0
        exact (mul_eq_zero.mp hPhat0).resolve_left hcoef_ne
      rw [div_eq_mul_inv]
      exact ⟨hP0', mul_pos (by positivity) (inv_pos.mpr hv_pos)⟩
    · intro _ x hx
      rw [Finset.mem_image] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨_, hLv, hvU⟩ := hS_fin_prop v hv
      have hv_pos : 0 < v := lt_trans hL_pos hLv
      have hb_pos : 0 < (b : ℝ) := by positivity
      refine ⟨⟨iMin, ?_⟩, ⟨iMax, ?_⟩⟩
      · dsimp only [U] at hvU
        rw [lt_div_iff₀ hv_pos]
        have h1 : r iMin * v < 1 := by
          have := mul_lt_mul_of_pos_left hvU (hr_pos iMin)
          rwa [mul_inv_cancel₀ (hr_pos iMin).ne'] at this
        nlinarith
      · dsimp only [L] at hLv
        rw [div_lt_iff₀ hv_pos]
        have h1 : 1 < r iMax * v := by
          have := mul_lt_mul_of_pos_left hLv (hr_pos iMax)
          rwa [mul_inv_cancel₀ (hr_pos iMax).ne'] at this
        nlinarith

/-- Theorem 1.2: Exact root counts and containment for every 2-block partition `h_{a,b}`. -/
theorem proof_thm_1_2_twoblock
    {d a b : ℕ} (hd : 2 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = d)
    (r : Fin (d - 1) → ℝ) (hr_anti : StrictAnti r) (hr_pos : ∀ i, 0 < r i) :
    let g := (Polynomial.X + Polynomial.C (∑ i, r i)) * ∏ i, (Polynomial.X - Polynomial.C (r i))
    let P := TgOp d d g ((Polynomial.X + Polynomial.C (b : ℝ)) ^ a *
      (Polynomial.X - Polynomial.C (a : ℝ)) ^ b)
    P.natDegree = d ∧
    IsRealRooted P ∧
    P.roots.Nodup ∧
    P.eval 0 ≠ 0 ∧
    (P.roots.filter (fun x => 0 < x)).card = a ∧
    (P.roots.filter (fun x => x < 0)).card = b ∧
    (2 ≤ b → ∀ x ∈ P.roots, 0 < x →
      (∃ i, (b : ℝ) * r i < x) ∧ (∃ i, x < (b : ℝ) * r i)) ∧
    (b = 1 → ∀ x, (x ∈ P.roots ∧ 0 < x) ↔ ∃ i, x = r i) ∧
    (2 ≤ a → ∀ x ∈ P.roots, x < 0 →
      (∃ i, -(a : ℝ) * r i < x) ∧ (∃ i, x < -(a : ℝ) * r i)) ∧
    (a = 1 → ∀ x, (x ∈ P.roots ∧ x < 0) ↔ ∃ i, x = -r i) := by
  classical
  intro g P
  obtain ⟨hP_deg, hP_0, S_pos, hSpos_card, hSpos_prop, hSpos_b2, hSpos_b1⟩ :=
    twoblock_pos_roots_core hd ha hb hab r hr_anti hr_pos
  -- Apply the same theorem with (a, b) swapped to get P_swap(t) = (-1)^d * P(-t)
  set P_swap : Polynomial ℝ := TgOp d d g ((Polynomial.X + Polynomial.C (a : ℝ)) ^ b *
    (Polynomial.X - Polynomial.C (b : ℝ)) ^ a)
  obtain ⟨_, _, S_pos', hSpos'_card, hSpos'_prop, hSpos'_a2, hSpos'_a1⟩ :=
    twoblock_pos_roots_core hd hb ha (by omega : b + a = d) r hr_anti hr_pos
  -- Prove reflection symmetry: P_swap = C ((-1)^d) * P.comp (-X)
  have hrefl : P_swap = Polynomial.C ((-1 : ℝ) ^ d) * P.comp (Polynomial.C (-1 : ℝ) * Polynomial.X) := by
    have hh_refl : (Polynomial.X + Polynomial.C (a : ℝ)) ^ b * (Polynomial.X - Polynomial.C (b : ℝ)) ^ a =
        Polynomial.C ((-1 : ℝ) ^ d) *
          (((Polynomial.X + Polynomial.C (b : ℝ)) ^ a * (Polynomial.X - Polynomial.C (a : ℝ)) ^ b).comp
            (Polynomial.C (-1 : ℝ) * Polynomial.X)) := by
      simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, map_neg, map_one, neg_one_mul]
      have h1 : (-Polynomial.X + Polynomial.C (b : ℝ)) ^ a =
          Polynomial.C ((-1 : ℝ) ^ a) * (Polynomial.X - Polynomial.C (b : ℝ)) ^ a := by
        have : -Polynomial.X + Polynomial.C (b : ℝ) = Polynomial.C (-1 : ℝ) * (Polynomial.X - Polynomial.C (b : ℝ)) := by
          rw [map_neg, map_one]; ring
        rw [this, mul_pow, ← map_pow]
      have h2 : (-Polynomial.X - Polynomial.C (a : ℝ)) ^ b =
          Polynomial.C ((-1 : ℝ) ^ b) * (Polynomial.X + Polynomial.C (a : ℝ)) ^ b := by
        have : -Polynomial.X - Polynomial.C (a : ℝ) = Polynomial.C (-1 : ℝ) * (Polynomial.X + Polynomial.C (a : ℝ)) := by
          rw [map_neg, map_one]; ring
        rw [this, mul_pow, ← map_pow]
      rw [h1, h2]
      have hp : ((-1 : ℝ) ^ d) * (((-1 : ℝ) ^ a) * ((-1 : ℝ) ^ b)) = 1 := by
        rw [← pow_add, hab, ← pow_add, ← two_mul, pow_mul]; norm_num
      calc (Polynomial.X + Polynomial.C (a : ℝ)) ^ b * (Polynomial.X - Polynomial.C (b : ℝ)) ^ a
          = Polynomial.C (((-1 : ℝ) ^ d) * (((-1 : ℝ) ^ a) * ((-1 : ℝ) ^ b))) *
              ((Polynomial.X + Polynomial.C (a : ℝ)) ^ b * (Polynomial.X - Polynomial.C (b : ℝ)) ^ a) := by
            rw [hp, map_one, one_mul]
        _ = Polynomial.C ((-1 : ℝ) ^ d) *
              (Polynomial.C ((-1 : ℝ) ^ a) * (Polynomial.X - Polynomial.C (b : ℝ)) ^ a *
                (Polynomial.C ((-1 : ℝ) ^ b) * (Polynomial.X + Polynomial.C (a : ℝ)) ^ b)) := by
            simp only [map_mul]; ring
    ext m
    dsimp only [P_swap, P]
    rw [Polynomial.coeff_C_mul, tb_coeff_comp_C_mul_X, tb_coeff_TgOp, tb_coeff_TgOp]
    split_ifs with hm
    · unfold normCoeff
      rw [hh_refl, Polynomial.coeff_C_mul, tb_coeff_comp_C_mul_X]
      have hpow : (-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - (d - m)) = (-1 : ℝ) ^ d * (-1 : ℝ) ^ m := by
        rw [Nat.sub_sub_self hm.1]
      have hsign : (-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - (d - m)) = (-1 : ℝ) ^ d * (-1 : ℝ) ^ m := hpow
      rw [Nat.sub_sub_self hm.1]
      ring
    · simp
  let S_neg : Finset ℝ := S_pos'.image (fun y => -y)
  have hSneg_card : S_neg.card = b := by
    rw [Finset.card_image_of_injective _ neg_injective, hSpos'_card]
  have hSneg_prop : ∀ x ∈ S_neg, P.eval x = 0 ∧ x < 0 := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨hP'0, hy_pos⟩ := hSpos'_prop y hy
    change P_swap.eval y = 0 at hP'0
    rw [hrefl, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, neg_one_mul] at hP'0
    exact ⟨(mul_eq_zero.mp hP'0).resolve_left (pow_ne_zero d (by norm_num)), neg_lt_zero.mpr hy_pos⟩
  have hdisj : Disjoint S_pos S_neg := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (hSpos_prop x hx1).2
    have h2 := (hSneg_prop x hx2).2
    linarith
  have hP_ne : P ≠ 0 := fun h => by
    change P.eval 0 ≠ 0 at hP_0
    rw [h] at hP_0; simp at hP_0
  have hsub : (S_pos ∪ S_neg).val ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ S_pos ∪ S_neg
    · rw [Multiset.count_eq_one_of_mem (S_pos ∪ S_neg).nodup hx]
      rw [Finset.mem_union] at hx
      rcases hx with h1 | h2
      · exact Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hP_ne).mpr (hSpos_prop x h1).1)
      · exact Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hP_ne).mpr (hSneg_prop x h2).1)
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  have hunion_card : (S_pos ∪ S_neg).card = d := by
    rw [Finset.card_union_of_disjoint hdisj, hSpos_card, hSneg_card, hab]
  have hroots_eq : P.roots = (S_pos ∪ S_neg).val := by
    have hle : P.roots.card ≤ (S_pos ∪ S_neg).val.card := by
      have h1 : P.roots.card ≤ d := by
        change P.natDegree = d at hP_deg
        exact hP_deg ▸ Polynomial.card_roots' P
      change P.roots.card ≤ (S_pos ∪ S_neg).card
      omega
    exact (Multiset.eq_of_le_of_card_le hsub hle).symm
  have hunion_val : (S_pos ∪ S_neg).val = S_pos.val + S_neg.val := by
    have h := Finset.disjUnion_val S_pos S_neg hdisj
    rwa [Finset.disjUnion_eq_union] at h
  have hfilter_pos : P.roots.filter (fun x => 0 < x) = S_pos.val := by
    rw [hroots_eq, hunion_val, Multiset.filter_add]
    have h1 : Multiset.filter (fun x => 0 < x) S_pos.val = S_pos.val :=
      Multiset.filter_eq_self.mpr fun x hx => (hSpos_prop x hx).2
    have h2 : Multiset.filter (fun x => 0 < x) S_neg.val = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx => by linarith [(hSneg_prop x hx).2]
    rw [h1, h2, add_zero]
  have hfilter_neg : P.roots.filter (fun x => x < 0) = S_neg.val := by
    rw [hroots_eq, hunion_val, Multiset.filter_add]
    have h1 : Multiset.filter (fun x => x < 0) S_pos.val = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx => by linarith [(hSpos_prop x hx).2]
    have h2 : Multiset.filter (fun x => x < 0) S_neg.val = S_neg.val :=
      Multiset.filter_eq_self.mpr fun x hx => (hSneg_prop x hx).2
    rw [h1, h2, zero_add]
  refine ⟨hP_deg, ?_, ?_, hP_0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsRealRooted, Polynomial.splits_iff_card_roots, hroots_eq]
    change (S_pos ∪ S_neg).card = P.natDegree
    rw [hunion_card, hP_deg]
  · rw [hroots_eq]; exact (S_pos ∪ S_neg).nodup
  · rw [hfilter_pos]; exact hSpos_card
  · rw [hfilter_neg]; exact hSneg_card
  · intro hb2 x hx hx_pos
    have hx_mem : x ∈ S_pos := by
      have : x ∈ P.roots.filter (fun y => 0 < y) := Multiset.mem_filter.mpr ⟨hx, hx_pos⟩
      rwa [hfilter_pos] at this
    exact hSpos_b2 hb2 x hx_mem
  · intro hb1 x
    have hiff : (x ∈ P.roots ∧ 0 < x) ↔ x ∈ S_pos := by
      rw [← Multiset.mem_filter (p := fun y => 0 < y), hfilter_pos]; rfl
    exact hiff.trans (hSpos_b1 hb1 x)
  · intro ha2 x hx hx_neg
    have hx_mem : x ∈ S_neg := by
      have : x ∈ P.roots.filter (fun y => y < 0) := Multiset.mem_filter.mpr ⟨hx, hx_neg⟩
      rwa [hfilter_neg] at this
    rw [Finset.mem_image] at hx_mem
    obtain ⟨y, hy, rfl⟩ := hx_mem
    obtain ⟨⟨i1, hi1⟩, ⟨i2, hi2⟩⟩ := hSpos'_a2 ha2 y hy
    exact ⟨⟨i2, by linarith⟩, ⟨i1, by linarith⟩⟩
  · intro ha1 x
    have hiff : (x ∈ P.roots ∧ x < 0) ↔ x ∈ S_neg := by
      rw [← Multiset.mem_filter (p := fun y => y < 0), hfilter_neg]; rfl
    rw [hiff]
    constructor
    · intro hx
      rw [Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨i, rfl⟩ := (hSpos'_a1 ha1 y).mp hy
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨r i, (hSpos'_a1 ha1 (r i)).mpr ⟨i, rfl⟩, rfl⟩

end BLS082

end
