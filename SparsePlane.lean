module

public import FlatListed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

def SparsePlane (K : Knot) (t : Fin 6 → ℝ) : Prop :=
  ∃ P ∈ Support.planes K, (∀ i, K.curve (t i) ∈ P) ∧ SparseSix K t P

theorem Selected.sparsePlane {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {x : FrameBase τ} {a b : Time} {p u v : ℝ} {X Y : Point} (sel : Selected K hw hs x)
    (fit : Fit K (orderedTimes hw hs x a b) p u v X Y) (ahead : AheadHits K x a b)
    (no : ¬ Minor.HasCertificate K) (sp : ¬ CollinearFrame K hw hs x →
      ∀ P ∈ Support.planes K, SparseSix K (orderedTimes hw hs x a b) P) :
    SparsePlane K (orderedTimes hw hs x a b) := by
  by_cases cf : CollinearFrame K hw hs x
  · have line := all_on_frame_line fit cf
    have co : CompletedForward K hw hs x := ⟨a,b,fit.order,fit.width,fit.separated,line,ahead⟩
    obtain ⟨H,d,hn,inside⟩ := sel.2.1 co
    have e (j : Fin 4) : H (vertices K w x j) = d := by
      rw [← clock_vertices]
      exact (show clock w x j ∈ K.curve ⁻¹' {y | H y = d} from interior_subset (inside j))
    refine ⟨_,listed_of_collinear sel.1 cf hn inside,?_,?_⟩
    · exact fun i => (height_on_line (cf 0) (cf 1) (co.distinct.ne (by decide)) H
        ((e 1).trans (e 0).symm) (line i)).trans (e 0)
    have closed : IsClosed {y | H y = d} :=
      isClosed_eq H.continuous_of_finiteDimensional continuous_const
    have inactive (i) : vertices K w x i ∉ K.activeImage {y | H y = d} := by
      rw [← clock_vertices,K.curve_mem_activeImage_iff,K.activeTimes_eq closed]
      exact fun e => e.2 (inside i)
    have low : SparseHits K w x {y | H y = d} True True :=
      ⟨0,5,by decide,fun i hi => (inactive i hi).elim,fun _ => .inl rfl,fun _ => .inr rfl⟩
    exact low.on_six hw hs a b (fun _ => trivial) (fun _ => trivial)
  obtain ⟨P,hp,on⟩ := fitted_plane fit no cf
  exact ⟨P,hp,on,sp cf P hp⟩

end
end Tame.Ray.Box

end
