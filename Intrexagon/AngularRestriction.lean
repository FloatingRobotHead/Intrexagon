module

public import Intrexagon.AngularGeneric

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {t a b c i k x y z u v r s : ℝ} {V : Set ℝ} {A : Pt}
  {C H U : Set Pt}
open Graph TopologicalSpace

theorem Rich.restrict (h : Rich J C) (o : IsOpen U) : Rich J (closure (U ∩ C)) := by
  rintro V v ⟨x,m,a⟩
  obtain ⟨y,g,r,c⟩ := mem_closure_iff.mp a V v m
  obtain ⟨H,s,k,b⟩ := h (V ∩ U) (v.inter o) ⟨y,⟨g,r⟩,c⟩
  exact ⟨H,fun i z => ⟨(s z).1.1,subset_closure ⟨(s z).1.2,(s z).2⟩⟩,k,b⟩

theorem Approach.hit (h : Approach J K t A) :
    ∃ i ∈ Ioo t (t+1), depth J K t i < 0 ∧ proj J K t i = A := by
  obtain ⟨i,⟨n,e⟩,u,v⟩ := (h.and_eventually
    (show ∀ᶠ i in 𝓝 t, i ∈ Ioo (t-1) (t+1) from Ioo_mem_nhds (by linarith) (by linarith))).exists
  rcases lt_trichotomy i t with l|rfl|l
  · refine ⟨i+1,⟨by linarith,by linarith⟩,?_,?_⟩
    · simpa only [depth,ray,K.periodic i] using n
    simpa only [proj,alt,ray,K.periodic i] using e
  · simp at n
  exact ⟨i,⟨l,v⟩,n,e⟩

end
end Tame.Angle

end
