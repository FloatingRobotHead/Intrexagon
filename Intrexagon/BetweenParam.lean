module

public import Intrexagon.BetweenAdd

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Function Topology Filter
noncomputable section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S T D P : Set X} {U V W : Set Y} {B : Set Z} {x y : X} {s t : ℝ}
    {f : X × ℝ → X} {g : Y × ℝ → Y} {h : X → Y}

theorem Between.param [T2Space X] [Nonempty Z] {p : Z × ℝ → X} {M : Z → Prop}
    (k : IsCompact B) (c : ContinuousOn p (B ×ˢ times))
    (a : (fun z => p (z,0)) '' B = S) (b : (fun z => p (z,1)) '' B = T)
    (d : p '' (B ×ˢ times) = D)
    (i : ∀ x ∈ B, ∀ y ∈ B, ∀ s ∈ times, ∀ t ∈ times,
      p (x,s) = p (y,t) ↔ x = y ∧ (s = t ∨ M x)) : ∃ f, Between S T D f := by
  let u z := p (z,0)
  have q : Fit u B S :=
    ⟨c.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,start_time⟩),
      image_subset_iff.mp a.subset,fun _ m _ n e =>
        ((i _ m _ n _ start_time _ start_time).mp e).1,a.symm.subset⟩
  let v := invFunOn u B
  let w (x : X × ℝ) := (v x.1,x.2)
  let g := p ∘ w
  have r := q.inverse k
  have l (z) (m : z ∈ B) (t) : g (u z,t) = p (z,t) := by
    simp only [g,w,comp_apply,show v (u z) = z from q.left m]
  have j (z) (m : z ∈ B) : u z ∈ T ↔ M z := by
    rw [← b]
    constructor
    · rintro ⟨y,n,e⟩
      exact ((i z m y n _ start_time _ end_time).mp e.symm).2.resolve_left zero_ne_one
    intro h
    exact ⟨z,m,(i z m z m _ end_time _ start_time).mpr ⟨rfl,Or.inr h⟩⟩
  have t : MapsTo w (S ×ˢ times) (B ×ˢ times) := fun _ m => ⟨r.maps m.1,m.2⟩
  refine ⟨g,c.comp
    ((r.cont.comp (continuous_fst.continuousOn (s:=S ×ˢ times)) (fun _ h => h.1)).prodMk
      continuous_snd.continuousOn) t,?_,?_,?_,?_⟩
  · intro x m
    exact q.right m
  · have h : EqOn ((fun x => g (x,1)) ∘ u) (fun z => p (z,1)) B := fun _ m => l _ m 1
    rw [← q.image,← image_comp,h.image_eq,b]
  · have e : w '' (S ×ˢ times) = B ×ˢ times := by
      refine Subset.antisymm (image_subset_iff.mpr t) ?_
      rintro ⟨z,s⟩ ⟨m,n⟩
      exact ⟨(u z,s),⟨q.maps m,n⟩,Prod.ext (q.left m) rfl⟩
    rw [show g = p ∘ w from rfl,image_comp,e,d]
  intro x m y n s h t a
  obtain ⟨z,o,rfl⟩ := q.onto m
  obtain ⟨y,b,rfl⟩ := q.onto n
  rw [l _ o,l _ b,i _ o _ b s h t a,q.inj.eq_iff o b,j z o]

end
end Tame

end
