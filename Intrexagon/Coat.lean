module

public import Intrexagon.SidePlane

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}

def skin (f : X → ℝ) := {x | f x = 0}
def band (f d : X → ℝ) := {z : X × ℝ | f z.1 = 0 ∧ 0 ≤ z.2 ∧ z.2 ≤ d z.1}

structure Layer (f : X → ℝ) where
  d : X → ℝ
  J : X × ℝ → X
  E : X ≃ₜ X
  cd : Continuous d
  pos : ∀ x, 0 ≤ d x
  c : ContinuousOn J (band f d)
  inj : InjOn J (band f d)
  start : ∀ x, f x = 0 → J (x,0) = x
  finish : ∀ x, f x = 0 → J (x,d x) = E x
  keeps : ∀ x, 0 ≤ f x → 0 ≤ f (E x)
  keeps_open : ∀ x, 0 < f x → 0 < f (E x)
  covers : ∀ x, x ∈ J '' band f d ↔ 0 ≤ f x ∧ f (E.symm x) ≤ 0

variable (A B : Layer f)

theorem band_closed (s : IsClosed (skin f)) (c : Continuous d) : IsClosed (band f d) :=
  (s.preimage continuous_fst).inter ((isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd (c.comp continuous_fst)))

theorem base (m : f x = 0) : (x,(0:ℝ)) ∈ band f A.d := ⟨m,le_rfl,A.pos x⟩
theorem end_mem (m : f x = 0) : (x,A.d x) ∈ band f A.d := ⟨m,A.pos x,le_rfl⟩

theorem back (t : z ∈ band f A.d) : f (A.E.symm (A.J z)) ≤ 0 :=
  ((A.covers _).mp (mem_image_of_mem _ t)).2
theorem front (t : z ∈ band f A.d) : 0 ≤ f (A.J z) :=
  ((A.covers _).mp (mem_image_of_mem _ t)).1

theorem base_iff (t : z ∈ band f A.d) : f (A.J z) = 0 ↔ z.2 = 0 := by
  constructor
  · intro h
    exact congrArg Prod.snd (A.inj t (base A h) (A.start _ h).symm)
  intro h
  rw [show z = (z.1,(0:ℝ)) from Prod.ext rfl h,A.start _ t.1]
  exact t.1

theorem end_iff (t : z ∈ band f A.d) :
    f (A.E.symm (A.J z)) = 0 ↔ z.2 = A.d z.1 := by
  constructor
  · intro h
    have e := A.inj t (end_mem A h) ((A.finish _ h).trans (A.E.apply_symm_apply _)).symm
    exact (congrArg Prod.snd e).trans ((congrArg A.d (congrArg Prod.fst e)).symm)
  intro h
  rw [show z = (z.1,A.d z.1) from Prod.ext rfl h,A.finish _ t.1,A.E.symm_apply_apply]
  exact t.1

theorem overlap {w : X × ℝ} (t : z ∈ band f A.d) (u : w ∈ band f B.d)
    (e : A.J z = A.E (B.J w)) : z = (w.1,A.d w.1) ∧ w.2 = 0 := by
  have k := back A t
  rw [e,A.E.symm_apply_apply] at k
  have o := (base_iff B u).mp (le_antisymm k (front B u))
  have q : A.J z = A.J (w.1,A.d w.1) := by
    conv_lhs => rw [e,show w = (w.1,(0:ℝ)) from Prod.ext rfl o,B.start _ u.1]
    rw [A.finish _ u.1]
  exact ⟨A.inj t (end_mem A u.1) q,o⟩

def empty (f : X → ℝ) : Layer f where
  d := fun _ => 0
  J := Prod.fst
  E := Homeomorph.refl _
  cd := continuous_const
  pos _ := le_rfl
  c := continuous_fst.continuousOn
  inj := fun _ i _ j e => Prod.ext e ((le_antisymm i.2.2 i.2.1).trans
    (le_antisymm j.2.1 j.2.2))
  start _ _ := rfl
  finish _ _ := rfl
  keeps _ h := h
  keeps_open _ h := h
  covers x := by
    constructor
    · rintro ⟨z,m,rfl⟩
      exact ⟨m.1.ge,m.1.le⟩
    rintro ⟨a,b⟩
    exact ⟨(x,0),⟨le_antisymm b a,le_rfl,le_rfl⟩,rfl⟩

end
end Tame.Coat

end
