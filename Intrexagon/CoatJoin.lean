module

public import Intrexagon.Coat

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}
variable (A B : Layer f)

def drop (d : X → ℝ) (z : X × ℝ) := (z.1,z.2-d z.1)
def lift (d : X → ℝ) (z : X × ℝ) := (z.1,z.2+d z.1)

def stack (A B : Layer f) (z : X × ℝ) : X :=
  if z.2 ≤ A.d z.1 then A.J z else A.E (B.J (drop A.d z))

theorem stack_left (t : z ∈ band f A.d) : stack A B z = A.J z := ite_eq_left t.2.2

theorem stack_right (t : z ∈ band f B.d) :
    stack A B (lift A.d z) = A.E (B.J z) := by
  unfold stack lift
  split
  next n =>
    have w : z.2 = 0 := le_antisymm (by linarith) t.2.1
    rw [w,zero_add,A.finish _ t.1]
    conv_rhs => rw [show z = (z.1,(0:ℝ)) from Prod.ext rfl w,B.start _ t.1]
  simp only [drop,add_sub_cancel_right,Prod.mk.eta]

omit [TopologicalSpace X] in
theorem undrop (d : X → ℝ) (z : X × ℝ) : lift d (drop d z) = z := by simp [lift,drop]
omit [TopologicalSpace X] in
theorem unlift (d : X → ℝ) (z : X × ℝ) : drop d (lift d z) = z := by simp [lift,drop]

theorem bands : band f (A.d + B.d) = band f A.d ∪ drop A.d ⁻¹' band f B.d := by
  ext z
  simp only [band,mem_ofPred_eq,Pi.add_apply,mem_union,mem_preimage,drop]
  have i := A.pos z.1
  have j := B.pos z.1
  grind

theorem split_mem (m : z ∈ band f (A.d+B.d)) :
    z ∈ band f A.d ∨ ∃ y ∈ band f B.d, z = lift A.d y := by
  rw [bands] at m
  exact m.imp_right fun n => ⟨_,n,(undrop A.d z).symm⟩

theorem stack_inj : InjOn (stack A B) (band f (A.d+B.d)) := by
  have cross {u v} (h : u ∈ band f A.d) (k : v ∈ band f B.d)
      (e : stack A B u = stack A B (lift A.d v)) : u = lift A.d v := by
    rw [stack_left A B h,stack_right A B k] at e
    obtain ⟨l,r⟩ := overlap A B h k e
    simp [l,lift,r]
  intro x s y t e
  rcases split_mem A B s with m|⟨u,m,rfl⟩ <;>
    rcases split_mem A B t with n|⟨v,n,rfl⟩
  · rw [stack_left A B m,stack_left A B n] at e
    exact A.inj m n e
  · exact cross m n e
  · exact (cross n m e.symm).symm
  rw [stack_right A B m,stack_right A B n] at e
  exact congrArg _ (B.inj m n (A.E.injective e))

theorem stack_cont (k : IsClosed (skin f)) :
    ContinuousOn (stack A B) (band f (A.d+B.d)) := by
  have c : Continuous (drop A.d) := continuous_fst.prodMk (continuous_snd.sub
    (A.cd.comp continuous_fst))
  rw [bands]
  apply ContinuousOn.union_of_isClosed _ _ (band_closed k A.cd)
    ((band_closed k B.cd).preimage c)
  · exact A.c.congr fun _ m => stack_left A B m
  apply (A.E.continuous.comp_continuousOn (B.c.comp c.continuousOn (mapsTo_preimage _ _))).congr
  intro z t
  simpa only [undrop,comp_apply] using stack_right A B (z := drop A.d z) t

theorem stack_image :
    stack A B '' band f (A.d+B.d) = A.J '' band f A.d ∪ A.E '' (B.J '' band f B.d) := by
  ext x
  constructor
  · rintro ⟨z,m,rfl⟩
    rcases split_mem A B m with n|⟨u,n,rfl⟩
    · exact .inl ⟨_,n,(stack_left A B n).symm⟩
    exact .inr ⟨_,mem_image_of_mem _ n,(stack_right A B n).symm⟩
  rw [bands]
  rintro (⟨z,m,rfl⟩|⟨_,⟨z,m,rfl⟩,rfl⟩)
  · exact ⟨z,Or.inl m,stack_left A B m⟩
  exact ⟨lift A.d z,Or.inr (by rwa [mem_preimage,unlift]),stack_right A B m⟩

def add (k : IsClosed (skin f)) : Layer f where
  d := A.d+B.d
  J := stack A B
  E := B.E.trans A.E
  cd := A.cd.add B.cd
  pos x := add_nonneg (A.pos x) (B.pos x)
  c := stack_cont A B k
  inj := stack_inj A B
  start x m := (stack_left A B (base A m)).trans (A.start x m)
  finish x m := by
    rw [Pi.add_apply,add_comm]
    exact (stack_right A B (end_mem B m)).trans (congrArg A.E (B.finish x m))
  keeps x h := A.keeps _ (B.keeps x h)
  keeps_open x h := A.keeps_open _ (B.keeps_open x h)
  covers x := by
    rw [stack_image,mem_union,A.covers,← Homeomorph.preimage_symm,mem_preimage,B.covers]
    change _ ↔ 0 ≤ f x ∧ f (B.E.symm (A.E.symm x)) ≤ 0
    have a (m : 0 ≤ f (A.E.symm x)) : 0 ≤ f x := by simpa using A.keeps _ m
    have b (m : f (A.E.symm x) ≤ 0) : f (B.E.symm (A.E.symm x)) ≤ 0 := by
      by_contra! n
      exact m.not_gt (by simpa using B.keeps_open _ n)
    exact ⟨fun m => m.elim (fun h => ⟨h.1,b h.2⟩) (fun h => ⟨a h.1,h.2⟩),fun m =>
      (le_total (f (A.E.symm x)) 0).imp (fun h => ⟨m.1,h⟩) (fun h => ⟨h,m.2⟩)⟩

end
end Tame.Coat

end
