module

public import Tame.StandardTorusLiftedProfile
public import Tame.StandardTorusLift
public import Tame.StandardTorusSourceAngles
public import Tame.TorusLift
public import Tame.LineFamily

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Diagram.StandardMatch
open Real Set OneHole OneHole.Extraction.SideDiagram
noncomputable section

private theorem whole_trefoil (K : Knot) (sub : torusTrefoil true ⊆ range K.curve) :
    range K.curve = torusTrefoil true := by
  refine Subset.antisymm ?_ sub
  rintro _ ⟨a,rfl⟩
  by_contra off
  let B := Icc a (a+1) ∩ K.curve ⁻¹' torusTrefoil true
  have cl : IsClosed (torusTrefoil true) := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have emb := Ray.turn_embedding K (cl.preimage K.continuous) (a := a) off
  have im : range (fun t : B => K.curve t) = torusTrefoil true :=
    (range_domRestrict K.curve B).trans (Ray.turn_image K sub a)
  let e := emb.toHomeomorph.trans (Homeomorph.setCongr im)
  let f (t : ℝ) := (e.symm (mirrorPoint t)).val
  have cm : Continuous mirrorPoint := (continuous_refPoint true).subtype_mk _
  have c : Continuous f := (e.symm.continuous.comp cm).subtype_val
  have per : mirrorPoint (π+π) = mirrorPoint 0 := by
    apply Subtype.ext
    rw [← two_mul]
    change refPoint true (2*π) = refPoint true 0
    simpa using ref_period true 0
  obtain ⟨t,_,same⟩ := Ray.half_turn c pi_pos (congrArg (fun u => (e.symm u).val) per)
  have eq : mirrorPoint t = mirrorPoint (t+π) := e.symm.injective (Subtype.ext same)
  have d := common_phase (s := t) (t := t+π) (congrArg (fun u : torusTrefoil true => planar u.val) eq)
    (neg_injective (congrArg (fun u : torusTrefoil true => u.val 2) eq))
  rw [cos_add_pi,sin_add_pi,Prod.mk.injEq] at d
  nlinarith [cos_sq_add_sin_sq t,d.1,d.2]

private theorem isotopic_of_inclusion {A B C : Set Space} (knot : ∃ K : Knot, range K.curve = A)
    (g : AmbientIsotopic A B) (h : AmbientIsotopic C (torusTrefoil true)) (sub : C ⊆ B) :
    AmbientIsotopic A (torusTrefoil true) := by
  suffices B = C by exact g.trans (this.symm ▸ h)
  obtain ⟨K,rfl⟩ := knot
  obtain ⟨G,_,_,_,rfl⟩ := g
  obtain ⟨J,_,_,_,e⟩ := h
  let one : Time := ⟨1,by constructor <;> norm_num⟩
  let H := (G one).trans (J one)
  let L : Knot := ⟨H ∘ K.curve,K.periodic.comp H,H.continuous.comp K.continuous,
    fun _ a _ b p => K.embedded a b (H.injective p)⟩
  have q : range L.curve = (J one) '' ((G one) '' range K.curve) := by
    rw [image_image,← range_comp]
    rfl
  apply (J one).injective.image_injective
  rw [← q,e]
  exact whole_trefoil L (by rw [q,← e]; exact image_mono sub)

theorem matched_inclusion (F : Plane → Plane)
    (tri : ∀ t, 0≤cos t → F (alignCentered (sheetPoint triangleGauge t))=torusScreen t)
    (pent : ∀ t, cos t≤0 → F (alignCentered (sheetPoint pentagonGauge t))=torusScreen t) :
    range (fun x : Icc 0 (2*π) => liftPoint (torusScreen x) (polygonHeight x)) ⊆
      (fun w : Space => liftPoint (F (alignCentered (centered w))) (w 2)) ''
        range (polygonMap standardVertices) := by
    rintro _ ⟨u,rfl⟩
    let t := u.val
    let h := polygonHeight t
    have go {p : Plane} (scr : F (alignCentered p)=torusScreen t) (prof : Over p h) :
        liftPoint (torusScreen t) h ∈
          (fun w : Space => liftPoint (F (alignCentered (centered w))) (w 2)) ''
            range (polygonMap standardVertices) := by
      obtain ⟨w,hw,e⟩ := prof
      have eq₁ : centered w=p := congrArg Prod.fst e
      have eq₂ : w 2=h := congrArg Prod.snd e
      exact ⟨w,hw, by dsimp only; rw [eq₁,eq₂,scr]⟩
    obtain ⟨gt,gp⟩ := sheet_gauge t
    obtain ⟨st,lt,sp,lp⟩ := sheet_sides t
    by_cases c : 0 ≤ cos t
    · apply go (tri t c)
      simp only [h,polygonHeight,branchHeight,c,ite_true]
      split_ifs with k
      · exact Over.upper (st.mp (by rw [sin_two_mul]; positivity)) (.inl ⟨gt,rfl⟩)
      have side := lt.mp (by
        rw [sin_two_mul]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos zero_le_two (le_of_not_ge k)) c)
      simpa only [triangleUpperHeight,min_comm] using!
        (Over.upper side (.inl ⟨(gauges_swap ..).1.trans gt,rfl⟩)).turn
    apply go (pent t (le_of_not_ge c))
    simp only [h,polygonHeight,branchHeight,c,ite_false]
    split_ifs with k
    · have side := lp.mp (by
        rw [sin_two_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge c))
      simpa only [pentagonUpperHeight,max_comm,abs_sub_comm] using!
        (Over.upper side (.inr ⟨(gauges_swap ..).2.trans gp,rfl⟩)).turn
    rw [neg_neg]
    exact Over.upper (sp.mp (by
      rw [sin_two_mul]
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos zero_le_two (le_of_not_ge k)) (le_of_not_ge c))) (.inr ⟨gp,rfl⟩)

theorem standard_isotopic_of_marks (F : Plane → Plane)
    (knot : ∃ K : Knot, range K.curve = (fun w : Space => liftPoint (alignCentered (centered w)) (w 2)) ''
      range (polygonMap standardVertices))
    (motion : ∀ S : Set Space, AmbientIsotopic S ((fun x => liftPoint (F (planar x)) (x 2)) '' S))
    (tri : ∀ t, 0≤cos t → F (alignCentered (sheetPoint triangleGauge t))=torusScreen t)
    (pent : ∀ t, cos t≤0 → F (alignCentered (sheetPoint pentagonGauge t))=torusScreen t)
    (last : AmbientIsotopic
      (range (fun x : Icc 0 (2*π) => liftPoint (torusScreen x) (polygonHeight x)))
      (torusTrefoil true)) :
    AmbientIsotopic ((fun w : Space => liftPoint (alignCentered (centered w)) (w 2)) ''
      range (polygonMap standardVertices)) (torusTrefoil true) := by
  have second := motion ((fun w : Space => liftPoint (alignCentered (centered w)) (w 2)) ''
    range (polygonMap standardVertices))
  rw [image_image] at second
  exact isotopic_of_inclusion knot second last (matched_inclusion F tri pent)
end
end Tame.Diagram.StandardMatch

end
