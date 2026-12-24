module

public import Intrexagon.BandRounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def flatten (g : ℝ → ℝ) (c : Continuous g) : Z ≃ₜ Z where
  toFun z := (z.1,z.2 - g z.1)
  invFun z := (z.1,z.2 + g z.1)
  left_inv := by intro z; simp
  right_inv := by intro z; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

structure Face (A B U V : Set Z) : Prop where
  dual : opposite U = V
  co : closure V = Uᶜ
  safe : Disjoint A U
  edge : ∀ x ∈ A, x ∈ closure U → Side U x ∧ x ∈ B ∧ x ∈ closure V

structure Wall (A B : Set Z) (J : Z ≃ₜ Z) (M : ℝ) (U V : Set Z) : Prop where
  front : Face A B U V
  back : Face B A V U
  reuse : ∀ A' B', Disjoint A' U → Disjoint B' V → Cone (J '' A') (J '' B') M

variable {A B U V : Set Z} {J : Z ≃ₜ Z} {g : ℝ → ℝ} {m M : ℝ}

theorem wall (h : Tight (J '' A) (J '' B) M g) :
    ∃ U V, Wall A B J M U V := by
  let L := J.trans (flatten g (h.bound.cont h.pos))
  let U := L ⁻¹' above
  let V := L ⁻¹' below
  have e (x : Z) : (L x).2 = (J x).2 - g (J x).1 := rfl
  have u (x : Z) : x ∈ U ↔ g (J x).1 < (J x).2 := by change 0 < (L x).2 ↔ _; rw [e,sub_pos]
  have v (x : Z) : x ∈ V ↔ (J x).2 < g (J x).1 := by change (L x).2 < 0 ↔ _; rw [e,sub_neg]
  have a : closure U = Vᶜ := by unfold U V; rw [← L.preimage_closure,closure_above]; rfl
  have b : closure V = Uᶜ := by unfold U V; rw [← L.preimage_closure,closure_below]; rfl
  have p (x) (m : x ∈ A) : (J x).2 ≤ g (J x).1 := h.lower _ (mem_image_of_mem J m)
  have q (x) (m : x ∈ B) : g (J x).1 ≤ (J x).2 := h.upper _ (mem_image_of_mem J m)
  have za : Disjoint A U := disjoint_left.mpr fun x m y => (p _ m).not_gt ((u x).mp y)
  have zb : Disjoint B V := disjoint_left.mpr fun x m y => (q _ m).not_gt ((v x).mp y)
  have eq (x : Z) (z : g (J x).1 = (J x).2) : x ∈ A ↔ x ∈ B := by
    simpa only [J.injective.mem_set_image] using h.equal _ z
  refine ⟨U,V,⟨by simp [opposite,a],b,za,?_⟩,
    ⟨by simp [opposite,b],a,zb,?_⟩,?_⟩
  · intro x m r
    rw [a,mem_compl_iff,v] at r
    have z := le_antisymm (not_lt.mp r) (p x m)
    exact ⟨(up_side (show (L x).2 = 0 by rw [e,z,sub_self])).pull,
      (eq _ z).mp m,by rw [b]; exact disjoint_left.mp za m⟩
  · intro x m r
    rw [b,mem_compl_iff,u] at r
    have z := le_antisymm (q x m) (not_lt.mp r)
    exact ⟨(down_side (show (L x).2 = 0 by rw [e,z,sub_self])).pull,
      (eq _ z).mpr m,by rw [a]; exact disjoint_left.mp zb m⟩
  rintro A' B' c d _ ⟨x,x0,rfl⟩ _ ⟨y,y0,rfl⟩
  have l : (J x).2 ≤ g (J x).1 :=
    le_of_not_gt fun k => disjoint_left.mp c x0 ((u x).mpr k)
  have r : g (J y).1 ≤ (J y).2 :=
    le_of_not_gt fun k => disjoint_left.mp d y0 ((v y).mpr k)
  exact (sub_le_sub l r).trans (h.bound _ _)

end
end Tame.Clear

end
