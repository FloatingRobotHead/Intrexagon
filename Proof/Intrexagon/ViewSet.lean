module

public import Intrexagon.TwoPlanes
public import Intrexagon.TraceSet

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Set Filter Topology Ray
noncomputable section

def StraightViewer (K : Knot) (t : ℝ) (I : Set ℝ) : Prop :=
  ∃ (a b : ℝ) (A n : Space), a < b ∧ Ioo a b ⊆ I ∧ K.curve t ∉ axisLine A n ∧
    ∀ u ∈ Ioo a b, K.curve u ∈ axisLine A n

structure ViewSet (K : Knot) (I C : Set ℝ) : Prop where
  cp : IsCompact C
  filled : C.Nonempty
  inside : C ⊆ I
  off : ∀ U : Set ℝ, IsOpen U → (U ∩ C).Nonempty →
    ∀ A n : Space, ∃ u ∈ U ∩ C, K.curve u ∉ axisLine A n

variable {K : Knot} {t x : ℝ} {I C : Set ℝ}

theorem Window.viewers (w : Window K t I) :
    StraightViewer K t I ∨ ∃ C : Set ℝ, ViewSet K I C := by
  by_cases hs : StraightViewer K t I
  · exact Or.inl hs
  right
  obtain ⟨x,hx,jx⟩ := w.changing_point
  obtain ⟨a,b,_,mem,sub⟩ := exists_Icc_mem_subset_of_mem_nhds (w.opened.mem_nhds hx)
  let J := interior (Icc a b)
  have op : IsOpen J := isOpen_interior
  have xJ : x ∈ J := mem_interior_iff_mem_nhds.mpr mem
  let C := closure (J ∩ changes K t)
  have inc : J ∩ changes K t ⊆ Icc a b := fun _ hz => interior_subset hz.1
  refine ⟨C,isCompact_Icc.closure_of_subset inc,
    ⟨x,subset_closure ⟨xJ,jx⟩⟩,(closure_minimal inc isClosed_Icc).trans sub,?_⟩
  intro U uo hit A v
  by_contra! incl
  obtain ⟨q,hq,mq⟩ := hit
  obtain ⟨y,hy,yj,yc⟩ := mem_closure_iff.mp mq U uo hq
  obtain ⟨l,r,ym,lr⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((uo.inter op).mem_nhds (show y ∈ U ∩ J from ⟨hy,yj⟩))
  have li : Ioo l r ⊆ I := fun _ h => sub (interior_subset (lr h).2)
  have small : Window K t (Ioo l r) :=
    ⟨isOpen_Ioo,isPreconnected_Ioo,li.trans w.sub,yc _ (Ioo_mem_nhds ym.1 ym.2)⟩
  have along (p) (hp : p ∈ Ioo l r ∩ changes K t) : K.curve p ∈ axisLine A v :=
    incl p ⟨(lr hp.1).1,subset_closure ⟨(lr hp.1).2,hp.2⟩⟩
  obtain ⟨miss,u,z,uz,smallsub,onl⟩ := small.line_interval along
  exact hs ⟨u,z,A,v,uz,smallsub.trans li,miss,onl⟩

end
end Tame.View

end
