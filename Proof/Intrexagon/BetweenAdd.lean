module

public import Intrexagon.Between

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Function Topology Filter
noncomputable section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S T D P : Set X} {U V W : Set Y} {B : Set Z} {x y : X} {s t : ℝ}
    {f : X × ℝ → X} {g : Y × ℝ → Y} {h : X → Y}

theorem Between.add (p : Between S T D f) (c : IsClosed S) (k : IsClosed P)
    (j : D ∩ P ⊆ S ∩ T) : ∃ g, Between (S ∪ P) (T ∪ P) (D ∪ P) g := by
  classical
  let g (x : X × ℝ) := if x.1 ∈ P then x.1 else f x
  have r (x) (i : x ∈ P) (t) : g (x,t) = x := ite_eq_left i
  have l (x) (i : x ∈ S) (t) (m : t ∈ times) : g (x,t) = f (x,t) := by
    by_cases n : x ∈ P
    · exact (r x n t).trans (p.fixed i (j ⟨p.left i,n⟩).2 m).symm
    exact ite_eq_right n
  have a : EqOn g f (S ×ˢ times) := fun x i => l x.1 i.1 _ i.2
  have b : EqOn g Prod.fst (P ×ˢ times) := fun x i => r x.1 i.1 _
  have u (x) (i : x ∈ S) (s) (m : s ∈ times) (n : g (x,s) ∈ P) : g (x,s) = x := by
    have v := l x i s m
    have q := (j ⟨show g (x,s) ∈ D from v.symm ▸ p.maps ⟨i,m⟩,n⟩).1
    exact ((p.fibers _ q x i 0 start_time _ m).mp ((p.start _ q).trans v)).1
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · rw [union_prod]
    exact (p.cont.congr a).union_of_isClosed (continuous_fst.continuousOn.congr b)
      (c.prod isClosed_Icc) (k.prod isClosed_Icc)
  · rintro x (i|i)
    · exact (l x i _ start_time).trans (p.start _ i)
    exact r x i _
  · have e : EqOn (fun x => g (x,1)) (fun x => f (x,1)) S := fun _ i => l _ i _ end_time
    have d : EqOn (fun x => g (x,1)) id P := fun _ i => r _ i _
    rw [image_union,e.image_eq,d.image_eq,image_id,p.finish]
  · rw [union_prod,image_union,a.image_eq,b.image_eq,p.all]
    exact congrArg (D ∪ ·) (Subset.antisymm (image_subset_iff.mpr fun _ i => i.1)
      (fun x i => ⟨(x,0),⟨i,start_time⟩,rfl⟩))
  intro x i y q s m t n
  constructor
  · intro e
    have l' : x = y := by
      rcases i with i|i <;> rcases q with q|q
      · rw [l x i s m,l y q t n] at e
        exact ((p.fibers _ i _ q s m t n).mp e).1
      · rw [r _ q] at e
        exact (u x i s m (e.symm ▸ q)).symm.trans e
      · rw [r _ i] at e
        exact e.trans (u y q t n (e ▸ i))
      rwa [r _ i,r _ q] at e
    subst y
    refine ⟨rfl,?_⟩
    by_cases z : x ∈ P
    · exact Or.inr (Or.inr z)
    have v := i.resolve_right z
    rw [l _ v _ m,l _ v _ n] at e
    exact (((p.fibers _ v _ v _ m _ n).mp e).2).imp_right Or.inl
  rintro ⟨rfl,w⟩
  by_cases z : x ∈ P
  · rw [r _ z,r _ z]
  have v := i.resolve_right z
  rw [l _ v _ m,l _ v _ n]
  exact (p.fibers _ v _ v _ m _ n).mpr ⟨rfl,w.imp_right (fun u => u.resolve_right z)⟩

end
end Tame

end
