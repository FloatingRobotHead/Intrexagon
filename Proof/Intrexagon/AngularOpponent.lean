module

public import Intrexagon.AngularBarriers

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s : ℝ} {I D F W : Set ℝ}
  {A B : Pt} {C H U : Set Pt}
open Graph Engulf
variable {g : ℝ → ℝ} {m : ℝ}

theorem factor_negative (n : depth J K t p < 0) (fi : front J K p i)
    (h : alt J K p t < alt J K p i) : factor J K t p i < 0 := by
  have l := factor_lt n (faces.mpr n) fi h
  simpa only [factor,depth_self,zero_mul] using l

theorem reciprocal_lt (n : depth J K t p < 0) (fi : front J K p i)
    (fj : front J K p j) (h : alt J K p t < alt J K p i)
    (l : alt J K p i < alt J K p j) :
    reciprocal J K t p i < reciprocal J K t p j :=
  (inv_lt_inv_of_neg (factor_negative n fi h)
    (factor_negative n fj (h.trans l))).mpr (factor_lt n fi fj l)

theorem reaches_side (c : Coverage J K t p D C) (si : SameAngle J K t p i)
    (fi : front J K p i) (nz : factor J K t p i ≠ 0)
    (h : ∀ᶠ x in 𝓝 i, proj J K p x ∈ closure U) :
    Axis.ReachesSide C (proj J K t p) U := by
  have e := fi.near tendsto_const_nhds tendsto_id
  have eq : proj J K p i = proj J K t p :=
    (si.central c.neg fi).2.trans (center c.neg)
  let σ := -factor J K t p i
  have ne := neg_ne_zero.mpr nz
  have neg : factor J K t p i / σ < 0 := by simp [σ,div_neg,div_self nz]
  refine ⟨σ,ne,?_⟩
  intro W w
  have z : ∀ᶠ u in 𝓝 i, proj J K p u ∈ W := e.2.2.eventually
    (eventually_mem_set.mpr (eq.symm ▸ w))
  have sign := ((factor_cont tendsto_const_nhds tendsto_id fi t).div_const σ).eventually
    (gt_mem_nhds neg)
  have v := c.others si (inter_mem (inter_mem z h) (inter_mem e.1 sign))
  filter_upwards [v] with B ⟨x,⟨a,f,n⟩,d,k⟩
  refine ⟨factor J K t p x / σ,n,?_⟩
  rw [div_mul_cancel₀ _ ne,← k,← read c.neg.ne d f]
  exact a

def Barrier (J : Camera) (K : Knot) (t p : ℝ) (C : Set Pt) (j : ℝ) (U : Set Pt) :=
  Side U (proj J K t p) ∧ Axis.ReachesSide C (proj J K t p) U ∧
  (∀ᶠ y in 𝓝 j, proj J K p y ∉ U ∧
    (proj J K p y ∈ closure U → proj J K p y ∈ weak J K p (ordinary J K p))) ∧
  ∃ F : Axis, F.Shows C (proj J K t p) ∧ F.Descends U ∧ F.PlacedOn J K t p j (-1) ∧
    (OnCone J K t C j → F.Curved (proj J K t p))

theorem Barrier.overlap (h : Barrier J K t p C j U) (k : Barrier J K t p C j H)
    (m : proj J K t p ∈ C) (s : SameAngle J K t p j) (f : front J K p j) :
    Overlap U H (proj J K t p) := by
  obtain ⟨u,w,_,F,z,a,r,t'⟩ := h
  obtain ⟨v,_,_,G,y,b,l,q⟩ := k
  have e : F.Agrees G C (proj J K t p) := by
    by_cases d : OnCone J K t C j
    · exact z.curved y m (t' d) (q d)
    exact z.same_side y s f (neg_ne_zero.mpr one_ne_zero) r l d
  exact e.overlap z m w a b u.touch v.touch

theorem GraphAt.strict (w : GraphAt C A a b g) (m : A ∈ C)
    (r : Rich J C) (f : Faithful J) (u : ConvexNear g (shear a b A).1) :
    StrictNear g (shear a b A).1 := by
  obtain ⟨I,v,q,_⟩ := w.patch m r f
  obtain ⟨l,r,h,c⟩ := u
  obtain ⟨x,y,z,d⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem v (isOpen_Ioo.mem_nhds h))
  have t : Nonlinear g (Ioo x y) := fun _ a _ b => q _ (d a).1 _ (d b).1
  exact ⟨x,y,z,t.strict (c.subset (d.trans inter_subset_right) (convex_Ioo x y))⟩

end
end Tame.Angle

end
