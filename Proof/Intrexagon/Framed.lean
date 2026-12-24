module

public import Intrexagon.CutShift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Level
variable {f : ℝ → Strip} {I : Set ℝ} {F : Set Strip} {D T : Set Z} {s t δ : ℝ} {u : Z}
  {x : Strip} {M : Strip ≃ₜ Strip}
variable {P Q : Set ℝ} {i j b e : ℝ} {G : Z ≃ₜ Z}

theorem ParallelAt.planar (h : ParallelAt f I M G i j) :
    ∃ H, Acts f I M H i ∧ Acts f I M H j := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨Homeomorph.refl _,a.mono (fun _ m => congrArg Prod.snd m),b.mono (fun _ m => congrArg Prod.snd m)⟩
  exact ⟨_,a,b⟩

theorem ParallelAt.framed (h : ParallelAt f I M G i j) (c : PairCone f I i j) :
    Framed (M ∘ f) I i j := by
  obtain ⟨J,m,n,w⟩ := c.framed
  obtain ⟨H,k,l⟩ := h.planar
  refine ⟨H.symm.trans J,m,n,?_⟩
  have g : ∀ᶠ w : ℝ × ℝ in 𝓝[I ×ˢ I] (j,i), (M (f w.1)).2 = H (f w.1).2 ∧
      (M (f w.2)).2 = H (f w.2).2 := by
    rw [nhdsWithin_prod_eq]
    exact Filter.Eventually.prod_mk l k
  filter_upwards [g,w] with x y r
  simp only [Missing,Function.comp_apply,Homeomorph.trans_apply,y.1,y.2,Homeomorph.symm_apply_apply]
  exact r

theorem thin_map (h : Graph.Thin T) (G : Z ≃ₜ Z) : Graph.Thin (G '' T) := by
  obtain ⟨A,c,y⟩ := h
  refine ⟨fun i => G '' A i,fun i => ⟨(c i).1.image G.continuous,?_⟩,?_⟩
  · apply isTotallyDisconnected_of_image G.symm.continuous.continuousOn G.symm.injective
    simpa only [image_image,Homeomorph.symm_apply_apply,image_id'] using (c i).2
  exact (image_mono y).trans (by rw [image_iUnion])

theorem parallel_errors (h : Pieces f I P Q) (q : WeakErrors f I P Q)
    (axis : ∀ x : Z, x.2 = 0 → G x = x)
    (old : ∀ i ∈ P, ∀ j ∈ Q, ((M ∘ f) j).1 < ((M ∘ f) i).1 →
      ((M ∘ f) i).2 = ((M ∘ f) j).2 →
      (f j).1 < (f i).1 ∧ (f i).2 = (f j).2 ∧ ParallelAt f I M G i j) :
    FramedErrors (M ∘ f) I P Q := by
  have inc : ErrorFootprint (M ∘ f) P Q ⊆ ErrorFootprint f P Q ∪ G '' ErrorFootprint f P Q := by
    rintro _ ⟨i,⟨m,j,n,l,e⟩,rfl⟩
    obtain ⟨x,y,p⟩ := old i m j n l e
    have old : (f i).2 ∈ ErrorFootprint f P Q := ⟨i,⟨m,j,n,x,y⟩,rfl⟩
    rcases p with ⟨c,_⟩|⟨c,_⟩
    · left
      change (M (f i)).2 ∈ ErrorFootprint f P Q
      rwa [c.at_point (h.first m)]
    exact Or.inr ⟨_,old,(c.here (h.first m)).symm⟩
  obtain ⟨H,k,s⟩ := thin_join q.small (thin_map q.small G)
  refine ⟨⟨H,k,inc.trans s⟩,?_,?_⟩
  · intro i m j n l e
    obtain ⟨x,y,p⟩ := old i m j n l e
    exact p.framed (q.cones _ m _ n x y)
  intro u e zero
  have y := inc e
  rcases y with v|⟨v,m,rfl⟩
  · exact q.off _ v zero
  exact q.off _ m ((congrArg Prod.snd (G.injective (axis _ zero))).symm.trans zero)

end
end Tame.Clear

end
