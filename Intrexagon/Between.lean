module

public import Intrexagon.FitFactors

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Function Topology Filter
noncomputable section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S T D P : Set X} {U V W : Set Y} {B : Set Z} {x y : X} {s t : ℝ}
    {f : X × ℝ → X} {g : Y × ℝ → Y} {h : X → Y}

abbrev times := Icc (0:ℝ) 1
theorem start_time : (0:ℝ) ∈ times := left_mem_Icc.mpr zero_le_one
theorem end_time : (1:ℝ) ∈ times := right_mem_Icc.mpr zero_le_one

structure Between (S T D : Set X) (f : X × ℝ → X) : Prop where
  cont : ContinuousOn f (S ×ˢ times)
  start : ∀ x ∈ S, f (x,0) = x
  finish : (fun x => f (x,1)) '' S = T
  all : f '' (S ×ˢ times) = D
  fibers : ∀ x ∈ S, ∀ y ∈ S, ∀ s ∈ times, ∀ t ∈ times,
    f (x,s) = f (y,t) ↔ x = y ∧ (s = t ∨ x ∈ T)

namespace Between
variable (p : Between S T D f)
include p

theorem left : S ⊆ D :=
  fun x m => p.all.subset ⟨(x,0),⟨m,start_time⟩,p.start _ m⟩
theorem right : T ⊆ D := by
  rw [← p.finish]
  rintro _ ⟨x,m,rfl⟩
  exact p.all.subset (mem_image_of_mem _ (show (x,(1:ℝ)) ∈ S ×ˢ times from ⟨m,end_time⟩))
theorem maps : MapsTo f (S ×ˢ times) D := image_subset_iff.mp p.all.subset

theorem fixed (m : x ∈ S) (n : x ∈ T) (i : t ∈ times) : f (x,t) = x :=
  ((p.fibers x m x m _ i _ start_time).mpr ⟨rfl,Or.inr n⟩).trans (p.start _ m)

theorem extend [T2Space X] [Nonempty X] [Nonempty Y] (k : IsCompact S)
    (q : Between U V W g) (a : Fit h S U) (e : ∀ x ∈ S, x ∈ T ↔ h x ∈ V) :
    ∃ H, Fit H D W ∧ EqOn H h S ∧ Fit H T V ∧
      ∀ x ∈ S, ∀ t ∈ times, H (f (x,t)) = g (h x,t) := by
  let b (u : X × ℝ) := (h u.1,u.2)
  have c : ContinuousOn b (S ×ˢ times) :=
    (a.cont.comp (continuous_fst.continuousOn (s:=S ×ˢ times)) (fun _ i => i.1)).prodMk continuous_snd.continuousOn
  have m : MapsTo b (S ×ˢ times) (U ×ˢ times) := fun _ i => ⟨a.maps i.1,i.2⟩
  have r : b '' (S ×ˢ times) = U ×ˢ times := by
    refine Subset.antisymm (image_subset_iff.mpr m) ?_
    rintro ⟨y,t⟩ ⟨i,j⟩
    obtain ⟨x,u,rfl⟩ := a.onto i
    exact ⟨(x,t),⟨u,j⟩,rfl⟩
  have u : (g ∘ b) '' (S ×ˢ times) = W := by rw [image_comp,r,q.all]
  have w : ∀ x ∈ S ×ˢ times, ∀ y ∈ S ×ˢ times, f x = f y ↔ (g ∘ b) x = (g ∘ b) y := by
    rintro ⟨x,s⟩ ⟨i,j⟩ ⟨y,t⟩ ⟨l,n⟩
    change f (x,s) = f (y,t) ↔ g (h x,s) = g (h y,t)
    rw [p.fibers _ i _ l _ j _ n,q.fibers _ (a.maps i) _ (a.maps l) _ j _ n,e _ i,a.inj.eq_iff i l]
  obtain ⟨H,j,s⟩ := Fit.factors (k.prod isCompact_Icc) p.cont (q.cont.comp c m) p.all u w
  have z (x) (i : x ∈ S) (t) (b : t ∈ times) : H (f (x,t)) = g (h x,t) := s (x,t) ⟨i,b⟩
  refine ⟨H,j,?_,?_,z⟩
  · intro x i
    simpa only [p.start _ i,q.start _ (a.maps i)] using z x i 0 start_time
  have t : H '' T = V := by
    rw [← p.finish,← image_comp]
    have r : EqOn (H ∘ fun x => f (x,1)) ((fun y => g (y,1)) ∘ h) S := fun x i => z x i 1 end_time
    rw [r.image_eq,image_comp,a.image,q.finish]
  exact t ▸ j.restrict p.right

end Between
end
end Tame

end
