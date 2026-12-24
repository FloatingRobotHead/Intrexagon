module

public import Intrexagon.Sections

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Filter Topology PL Turn Stack
noncomputable section

theorem rising_product {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {a : (ℝ × V) → ℝ} (c : Continuous a)
    {M : ℝ} (bd : ∀ x, |a x| ≤ M)
    (rise : ∀ x y : (ℝ × V), x.2 = y.2 → x.1 < y.1 → x.1 + a x < y.1 + a y) :
    ∃ F : (ℝ × V) ≃ₜ (ℝ × V), Made F ∧ ∀ x, F x = (x.1 + a x,x.2) := by
  let f (x : (ℝ × V)) : (ℝ × V) := (x.1+a x,x.2)
  have cf : Continuous f := (continuous_fst.add c).prodMk continuous_snd
  let G (x : ℝ × V) (t : ℝ) := (f (t,x.2)).1
  have cg : Continuous G.uncurry := (cf.comp (continuous_snd.prodMk continuous_fst.snd)).fst
  have mono (x) : StrictMono (G x) := fun _ _ h => rise _ _ rfl h
  have bounds (x) : ∃ r s, G x r ≤ x.1 ∧ x.1 ≤ G x s := by
    refine ⟨x.1-M,x.1+M,?_,?_⟩
    · exact (add_le_add_right (abs_le.mp (bd (x.1-M,x.2))).2 _).trans_eq (sub_add_cancel _ _)
    · exact (add_neg_cancel_right x.1 M).symm.trans_le
        (add_le_add_right (abs_le.mp (bd (x.1+M,x.2))).1 _)
  obtain ⟨t,ct,eq⟩ := Vertical.continuous_crossing cg continuous_fst
    (fun x => (mono x).monotone) bounds
    (fun x _ _ a b lt => (mono x lt).ne (a.trans b.symm))
  let F : (ℝ × V) ≃ₜ (ℝ × V) :=
    { toFun := f
      invFun := fun x => (t x,x.2)
      left_inv := fun x => Prod.ext ((eq (f x) x.1).mp rfl).symm rfl
      right_inv := fun x => Prod.ext ((eq x (t x)).mpr rfl) rfl
      continuous_toFun := cf
      continuous_invFun := ct.prodMk continuous_snd }
  have r : Rising F := ⟨fun _ => rfl,rise⟩
  exact ⟨F,r.made,fun _ => rfl⟩

def halfMargin (r d : ℝ) := max 0 ((r-d)/2)

theorem halfMargin_le {r d : ℝ} (p : 0 ≤ r) (h : 0 ≤ d) : halfMargin r d ≤ r :=
  max_le p ((div_le_div_of_nonneg_right (sub_le_self _ h) zero_le_two).trans (half_le_self p))

theorem halfMargin_pos {r d : ℝ} : 0 < halfMargin r d ↔ d < r := by
  rw [halfMargin,lt_max_iff,or_iff_right (lt_irrefl _),div_pos_iff_of_pos_right two_pos,sub_pos]

theorem halfMargin_lip {V : Type*} [PseudoMetricSpace V] {x y : ℝ × V} {a b : ℝ} (r : ℝ)
    (e : x.2 = y.2) (l : x.1 < y.1) (d : |a-b| ≤ dist x y) :
    |halfMargin r a - halfMargin r b| < y.1-x.1 := by
  rw [Prod.dist_eq,e,dist_self,max_eq_left dist_nonneg,dist_comm,Real.dist_eq,
      abs_of_pos (sub_pos.mpr l)] at d
  rw [halfMargin,halfMargin,max_comm 0,max_comm 0]
  apply (abs_max_sub_max_le_abs _ _ _).trans_lt
  rw [← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos (two_pos : (0:ℝ) < 2),abs_sub_comm b a]
  exact (div_le_div_of_nonneg_right d zero_le_two).trans_lt (div_lt_self (sub_pos.mpr l) one_lt_two)

theorem add_step {x y a b : ℝ} (h : a-b < y-x) : x+a < y+b := by
  rwa [← sub_lt_iff_lt_add,add_sub_assoc,← lt_sub_iff_add_lt']

def clipped (r z : ℝ) := max (-r) (min r z)

theorem clip_of_small {r z : ℝ} (h : |z| ≤ r) : clipped r z = z := by
  rw [clipped,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem clip_at_zero (z : ℝ) : clipped 0 z = 0 := by
  rw [clipped,neg_zero,max_eq_left (min_le_left _ _)]

theorem clip_bounds {r : ℝ} (h : 0 ≤ r) (z : ℝ) :
    |clipped r z| ≤ r ∧ |clipped r z| ≤ |z| := by
  change |max (-r) (min r z)| ≤ r ∧ |max (-r) (min r z)| ≤ |z|
  have u := neg_nonpos.mpr h
  refine ⟨abs_le.mpr ⟨le_max_left ..,max_le (u.trans h) (min_le_left ..)⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · exact le_max_of_le_right (le_min ((neg_nonpos.mpr (abs_nonneg z)).trans h) (neg_abs_le z))
  exact max_le (u.trans (abs_nonneg z)) ((min_le_right ..).trans (le_abs_self z))

theorem clipped_product {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {w g : ℝ × V → ℝ} {r : ℝ}
    (cw : Continuous w) (bd : ∀ x, w x ∈ Icc 0 r)
    (lip : ∀ x y, x.2 = y.2 → x.1 < y.1 → |w x-w y| < y.1-x.1)
    (cg : Continuous g) (inc : ∀ x y, x.2 = y.2 → x.1 < y.1 → g x < g y) :
    ∃ F : (ℝ × V) ≃ₜ (ℝ × V), Made F ∧
      ∀ x, F x = (x.1 + clipped (w x) (g x - x.1),x.2) := by
  apply rising_product (cw.neg.max (cw.min (cg.sub continuous_fst)))
    (fun x => (clip_bounds (bd x).1 _).1.trans (bd x).2)
  intro x y e l
  have h := lip x y e l
  simp only [Pi.neg_apply,Pi.sub_apply]
  rw [add_max,add_max,add_min,add_min,add_sub_cancel,add_sub_cancel]
  refine max_lt_max (add_step ?_) (min_lt_min (add_step ((le_abs_self _).trans_lt h)) (inc x y e l))
  rw [neg_sub_neg]
  exact (le_abs_self _).trans_lt ((abs_sub_comm _ _).trans_lt h)

theorem rising_map {a : Strip → ℝ} (c : Continuous a)
    {M : ℝ} (bd : ∀ x, |a x| ≤ M)
    (rise : ∀ x y : Strip, x.2 = y.2 → x.1 < y.1 → x.1 + a x < y.1 + a y) :
    ∃ F : Strip ≃ₜ Strip, Made F ∧ ∀ x, F x = (x.1 + a x,x.2) :=
  rising_product c bd rise

theorem horizontal_x {a : Strip → ℝ} (c : Continuous a) {M : ℝ} (bd : ∀ x, |a x| ≤ M)
    (inc : ∀ x y : Strip, x.1 = y.1 → x.2.2 = y.2.2 → x.2.1 < y.2.1 →
      x.2.1 + a x < y.2.1 + a y) :
    ∃ X : Strip ≃ₜ Strip, Made X ∧ ∀ x, X x = (x.1,x.2.1 + a x,x.2.2) := by
  let T := roll.toHomeomorph
  have t : Made T := (PL.linear roll).made
  obtain ⟨G,g,e⟩ := rising_map (c.comp T.symm.continuous) (fun x => bd (T.symm x))
    (fun x y same lt => inc (T.symm x) (T.symm y) (congrArg Prod.snd same)
      (congrArg Prod.fst same) lt)
  refine ⟨(T.trans G).trans T.symm,(t.trans g).trans t.symm,?_⟩
  intro x
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,e,Function.comp_apply,
    Homeomorph.symm_apply_apply]
  rfl

theorem horizontal_y {a : Strip → ℝ} (c : Continuous a) {M : ℝ} (bd : ∀ x, |a x| ≤ M)
    (inc : ∀ x y : Strip, x.1 = y.1 → x.2.1 = y.2.1 → x.2.2 < y.2.2 →
      x.2.2 + a x < y.2.2 + a y) :
    ∃ X : Strip ≃ₜ Strip, Made X ∧ ∀ x, X x = (x.1,x.2.1,x.2.2 + a x) := by
  let T := roll.toHomeomorph
  have t : Made T := (PL.linear roll).made
  obtain ⟨G,g,e⟩ := rising_map (c.comp T.continuous) (fun x => bd (T x))
    (fun x y same lt => inc (T x) (T y) (show x.2.1 = y.2.1 by rw [same])
      (show x.2.2 = y.2.2 by rw [same]) lt)
  refine ⟨(T.symm.trans G).trans T,(t.symm.trans g).trans t,?_⟩
  intro x
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,e,Function.comp_apply,
    Homeomorph.apply_symm_apply]
  rfl

end
end Tame.Flow

end
