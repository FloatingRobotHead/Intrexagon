module

public import Intrexagon.AngularReturn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a k y z u v w s : ℝ} {I D V : Set ℝ} {A : Pt} {C : Set Pt}
open Graph

theorem Native.dense (n : Native J K t C) (k : IsCompact C) :
    C ⊆ closure (C ∩ {z | Approach J K t z}) := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp k
  intro A m
  refine mem_closure_iff.mpr ?_
  intro V o u
  obtain ⟨q,y,z⟩ := (dense_of_mem_residual n).inter_open_nonempty
    ((Subtype.val : C → Pt) ⁻¹' V) (o.preimage continuous_subtype_val) ⟨⟨A,m⟩,u⟩
  exact ⟨q,y,q.property,z⟩

theorem World.select (v : World J K t D C) (n : Native J K t C) (no : ¬ Minor.HasCertificate K)
    (fail : ¬ View.BoxAt K t) :
    ∀ᶠ A : C in residual C, ∀ p ∈ D, proj J K t p = A →
      Ready J K t D C p ∧ Selected J K t D C p ∧ Coverage J K t p D C := by
  filter_upwards [v.ready no fail,n] with A g a p m e
  have w := g p m e
  have s : Selected J K t D C p := ⟨w.toGood,by rwa [e],n.dense v.compact⟩
  exact ⟨w,s,s.cover⟩

theorem same_side_returns (w : View.Window K t I) (h : Bent K t I)
    (no : ¬ Minor.HasCertificate K) (fail : ¬ View.BoxAt K t) :
    ∃ J D C, World J K t D C ∧ Native J K t C ∧
      ∀ᶠ A : C in residual C, ∀ p ∈ D, proj J K t p = A →
        Ready J K t D C p ∧ Selected J K t D C p ∧ Coverage J K t p D C := by
  obtain ⟨_,_,_,_,v⟩ := first_viewers w h
  obtain ⟨_,_,_,g,_⟩ := v.align
  obtain ⟨J,D,C,u,n⟩ := g.switch (g.returns no fail)
  exact ⟨J,D,C,u,n,u.select n no fail⟩

end
end Tame.Angle

end
