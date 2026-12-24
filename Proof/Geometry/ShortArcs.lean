module

public import SectionLift
public import Tame.SupportPlanes
public import Tame.ContinuousChange
public import Tame.LineAndPlane

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Metric
noncomputable section

variable {K : Knot} {P : Set Space}

private theorem positive_through_point (hp : P ∈ Support.planes K)
    (l : LineParam) {t h s : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (a : K.curve t ∈ P) (b : K.curve (t+h) ∈ P)
    (hs : s ∈ Icc t (t+h)) (off : K.curve s ∉ P) : 0 < increase K l t h := by
  have mono := (lineCoordinate_properties K.continuous (axisLine_closed (K.curve l.1) _)
    (axisLine_nonempty _ _) (off_axis K _ _ (unit_dir l))).2.2.1
  have nn : 0 ≤ increase K l t h := sub_nonneg.mpr (mono (le_add_of_nonneg_right hh.1))
  refine nn.lt_of_ne fun zero => ?_
  have pos : 0 < h := hh.1.lt_of_ne fun e => by
    subst h
    rw [add_zero,Icc_self,mem_singleton_iff] at hs
    exact off (hs.symm ▸ a)
  have lt : h < 1 := hh.2.lt_of_ne fun e => by
    rw [increase,e,line_add_one,add_sub_cancel_left] at zero
    exact zero_ne_one zero
  have arc := arc_of_zero pos zero.symm
  have ne := knot_distinct K (lt_add_of_pos_right t pos) (add_lt_add_right lt t)
  have le := le_add_of_nonneg_right (a := t) pos.le
  obtain ⟨H,d,_,_,rfl,_⟩ := hp
  change H (K.curve t) = d at a
  change H (K.curve (t+h)) = d at b
  exact off ((height_on_line (arc t (left_mem_Icc.mpr le)) (arc (t+h) (right_mem_Icc.mpr le))
    ne H.toLinearMap (b.trans a.symm) (arc s hs)).trans a)

theorem short_arcs (hp : P ∈ Support.planes K) {u v : Space}
    (hu : u ∈ range K.curve ∩ P) (hv : v ∈ range K.curve ∩ P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ l : LineParam, ∀ t ∈ Icc (0 : ℝ) 2, ∀ h ∈ Icc (0 : ℝ) 1,
      K.curve t ∈ connectedComponentIn (range K.curve ∩ P) u →
      K.curve (t+h) ∈ connectedComponentIn (range K.curve ∩ P) v →
      increase K l t h < ε →
      ∀ s ∈ Icc t (t+h), K.curve s ∈ connectedComponentIn (range K.curve ∩ P) u := by
  let A := range K.curve ∩ P
  let C := connectedComponentIn A u
  let D := connectedComponentIn A v
  have sub : C ⊆ A := connectedComponentIn_subset _ _
  have sub' : D ⊆ A := connectedComponentIn_subset _ _
  have allIn {t h : ℝ} (le : t ≤ t+h) (a : K.curve t ∈ C)
      (on : ∀ s ∈ Icc t (t+h), K.curve s ∈ P) :
      ∀ s ∈ Icc t (t+h), K.curve s ∈ C := by
    rw [show C = _ from connectedComponentIn_eq a]
    have inc : K.curve '' Icc t (t+h) ⊆ A := by
      rintro _ ⟨s,hs,rfl⟩
      exact ⟨mem_range_self _,on s hs⟩
    exact fun s hs => (isPreconnected_Icc.image _ K.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (left_mem_Icc.mpr le)) inc (mem_image_of_mem _ hs)
  by_cases all : ∀ q, K.curve q ∈ P
  · exact ⟨1,one_pos,fun _ _ _ _ hh a _ _ => allIn (le_add_of_nonneg_right hh.1) a
      (fun s _ => all s)⟩
  obtain ⟨q,off⟩ := not_forall.mp all
  let : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let X := LineParam × Icc (0:ℝ) 2 × Time × Icc (0:ℝ) 3
  let t : X → ℝ := fun x => x.2.1.val
  let h : X → ℝ := fun x => x.2.2.1.val
  let s : X → ℝ := fun x => x.2.2.2.val
  have ct : Continuous t := continuous_snd.fst.subtype_val
  have ch : Continuous h := continuous_snd.snd.fst.subtype_val
  have cs : Continuous s := continuous_snd.snd.snd.subtype_val
  let B : Set X := {x | K.curve (t x) ∈ C ∧ K.curve (t x + h x) ∈ D ∧
    s x ∈ Icc (t x) (t x + h x) ∧ (C = D → K.curve (s x) = K.curve q)}
  have cl : IsClosed A := (knot_compact K).isClosed.inter (listed_closed hp)
  have compact : IsCompact B := by
    apply IsClosed.isCompact
    have closed : IsClosed {x : X | C = D → K.curve (s x) = K.curve q} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_eq (K.continuous.comp cs) continuous_const
    exact ((Slide.closed_component cl hu).preimage (K.continuous.comp ct)).inter
      (((Slide.closed_component cl hv).preimage (K.continuous.comp (ct.add ch))).inter
        (((isClosed_le ct cs).inter (isClosed_le cs (ct.add ch))).inter closed))
  let f : X → ℝ := fun x => increase K x.1 (t x) (h x)
  have cf : Continuous f := Split.increase_cont continuous_fst ct ch
  have strict (x) (hx : x ∈ B) : 0 < f x := by
    obtain ⟨a,b,hs,bad⟩ := hx
    have hh : h x ∈ Icc (0:ℝ) 1 := x.2.2.1.property
    have le := le_add_of_nonneg_right (a := t x) hh.1
    by_contra no
    have on := allIn le a (fun _ m => by_contra fun out => no
      (positive_through_point hp x.1 hh (sub a).2 (sub' b).2 m out))
    have e : C = D := (connectedComponentIn_eq (on _ (right_mem_Icc.mpr le))).trans
      (connectedComponentIn_eq b).symm
    exact off ((bad e) ▸ (sub (on _ hs)).2)
  obtain ⟨ε,he,low⟩ := compact.exists_forall_le' cf.continuousOn strict
  refine ⟨ε,he,?_⟩
  intro l a ha b hb left right small
  have avoid (y : ℝ) (hy : y ∈ Icc a (a+b)) (bad : C = D → K.curve y = K.curve q) : False := by
    have bound : y ∈ Icc (0:ℝ) 3 := ⟨ha.1.trans hy.1,hy.2.trans ((add_le_add ha.2 hb.2).trans_eq (by norm_num))⟩
    exact small.not_ge (low (l,⟨a,ha⟩,⟨b,hb⟩,⟨y,bound⟩) ⟨left,right,hy,bad⟩)
  have le : a ≤ a+b := le_add_of_nonneg_right hb.1
  have same : C = D := by_contra fun ne => avoid a (left_mem_Icc.mpr le) (fun e => (ne e).elim)
  have endC : K.curve (a+b) ∈ C := same.symm ▸ right

  obtain ⟨y,⟨ay,ya⟩,e⟩ := K.periodic.exists_mem_Ico zero_lt_one q a
  have after : a+b < y := lt_of_not_ge fun h => avoid y ⟨ay,h⟩ (fun _ => e.symm)
  rintro s ⟨ls,rs⟩
  rcases ls.eq_or_lt with rfl|l
  · exact left
  rcases rs.eq_or_lt with e'|r
  · exact e'.symm ▸ endC
  exact (connected_gap K l r after ya isPreconnected_connectedComponentIn
    (sub.trans inter_subset_left) left endC).resolve_right fun hy => off (e.symm ▸ (sub hy).2)

end
end Tame.Ray.Box

end
