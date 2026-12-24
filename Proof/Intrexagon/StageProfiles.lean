module

public import Intrexagon.BandLayout
public import Intrexagon.FiniteRooms

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

structure Profile (ι : Type*) where
  gate : ι → ℝ → ℝ
  cont : ∀ i, Continuous (gate i)
  bound : ∀ i z, gate i z ∈ Icc (0:ℝ) 1
  dis : ∀ i j, i ≠ j → ∀ z, gate i z ≠ 0 → gate j z = 0

structure Placed {ι : Type*} (D : Set Z) (h : Profile ι) (G : ι → Z ≃ₜ Z)
    (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  height : ∀ x, (M x).1 = x.1
  outside : ∀ x, x.2 ∉ D → M x = x
  quiet : ∀ x, (∀ i, h.gate i x.1 = 0) → M x = x
  plateau : ∀ i x, h.gate i x.1 = 1 → (M x).2 = G i x.2

variable {ι : Type*} {D : Set Z} {h : Profile ι} {G : ι → Z ≃ₜ Z} {M : Strip ≃ₜ Strip}
  {x : Strip}

theorem Profile.place [Finite ι] (h : Profile ι) (p : ∀ i, Liftable D (G i)) :
    ∃ M, Placed D h G M := by
  choose H a z e v w using fun i => p i (h.gate i) (h.cont i) (h.bound i)
  let S (i) := {x : Strip | h.gate i x.1 ≠ 0}
  have dis : Pairwise fun i j => Disjoint (S i) (S j) :=
    fun i j n => disjoint_left.mpr fun _ m b => b (h.dis _ _ n _ m)
  obtain ⟨M,t,on,off⟩ := Clear.place dis (fun i x n => e i x (not_not.mp n)) a
  have fix (x) (m : ∀ i, h.gate i x.1 = 0) : M x = x := off x (fun i n => n (m i))
  refine ⟨M,t,?_,?_,fix,?_⟩
  · intro x
    by_cases k : ∀ i, h.gate i x.1 = 0
    · rw [fix x k]
    obtain ⟨i,l⟩ := not_forall.mp k
    rw [on _ _ (show x ∈ S i from l),z]
  · intro x n
    by_cases k : ∀ i, h.gate i x.1 = 0
    · exact fix x k
    obtain ⟨i,l⟩ := not_forall.mp k
    rw [on _ _ (show x ∈ S i from l),v i x n]
  intro i x m
  rw [on i x (show x ∈ S i from m.trans_ne one_ne_zero),w i x m]

theorem stays_in_patch (off : ∀ x : Strip, x.2 ∉ D → M x = x) : (M x).2 ∈ D ↔ x.2 ∈ D := by
  constructor
  · intro m
    exact by_contra fun z => z (by rwa [off _ z] at m)
  intro m
  by_contra n
  exact n (by rw [M.injective (off _ n)]; exact m)

theorem Placed.safe (p : Placed D h G M) {F : Set Strip}
    (h0 : ∀ x ∈ F, x.2 ∈ D → ∀ i, h.gate i x.1 = 0) : EqOn M id F := by
  intro x m
  by_cases a : x.2 ∈ D
  · exact p.quiet x (h0 _ m a)
  exact p.outside _ a

end
end Tame.Clear

end
