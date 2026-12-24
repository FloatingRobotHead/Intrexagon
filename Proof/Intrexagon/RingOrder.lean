module

public import Intrexagon.RingCut

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S K L : Set R3} {x y : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {C : Set (Set R3)}
variable {u v z w : R3}

def rankAt (C : Set (Set R3)) (d : Plane → R3) :=
  {L ∈ C | L ⊆ face d}.ncard

theorem rank_lt (w : Rings K C) (q : Divide S d e) (l : seam d ∈ C)
    (m : panel d ⊆ face a) : rankAt C d < rankAt C a := by
  refine Set.ncard_lt_ncard ⟨fun _ h => ⟨h.1,h.2.trans ((face_sub d).trans m)⟩,?_⟩ (w.finite.sep _)
  intro n
  obtain ⟨x,h⟩ := loop_nonempty (w.loops _ l)
  exact disjoint_left.mp q.a.exclude ((n ⟨l,(seam_sub d).trans m⟩).2 h) h

structure Level (S : Set R3) (C : Set (Set R3)) (x y : R3) (d e : Plane → R3) : Prop where
  split : Divide S d e
  loop : seam d ∈ C
  first : x ∈ face d
  last : y ∈ face e

theorem Level.swap (h : Level S C x y d e) : Level S C y x e d :=
  ⟨h.split.symm,h.split.trace ▸ h.loop,h.last,h.first⟩

theorem Level.compare (h : Level S C x y d e) (g : Level S C x y a b) (w : Rings K C)
    (n : seam d ≠ seam a) :
    (panel d ⊆ face a ∧ panel b ⊆ face e) ∨ (panel a ⊆ face d ∧ panel e ⊆ face b) := by
  have comp (p : Level S C x y d e) (q : Level S C x y a b) (i : panel d ⊆ face a) :
      panel b ⊆ face e := by
    intro z m
    exact p.split.symm.out (q.split.right m) (fun t => disjoint_left.mp q.split.miss (i t) m)
  rcases g.split.only (loop_connected (w.loops _ h.loop)) ((seam_sub _).trans h.split.left)
    (w.sep _ h.loop _ g.loop n) with k|k
  · have m := g.split.smaller h.split k g.last h.last
    exact Or.inl ⟨m,comp h g m⟩
  rw [h.split.trace] at k
  have m := g.split.symm.smaller h.split.symm k g.first h.first
  refine Or.inr ⟨?_,m⟩
  intro z v
  exact h.split.out (g.split.left v) (fun t => disjoint_left.mp g.split.symm.miss (m t) v)

theorem Level.lt (h : Level S C x y d e) (g : Level S C x y a b) (w : Rings K C)
    (n : seam d ≠ seam a) (l : rankAt C d ≤ rankAt C a) :
    panel d ⊆ face a ∧ panel b ⊆ face e :=
  (h.compare g w n).resolve_right fun i => l.not_gt (rank_lt w g.split g.loop i.1)

theorem Level.le (h : Level S C x y d e) (g : Level S C x y a b) (w : Rings K C)
    (n : seam d ≠ seam a) : rankAt C d ≠ rankAt C a :=
  fun e => (rank_lt w h.split h.loop (h.lt g w n e.le).1).ne e

def distance (a b : ℕ) := a - b + (b - a)

theorem adjacent_values {α : Type*} (f : α → ℕ) (X Y : Set α) (m : X.Nonempty) (n : Y.Nonempty)
    (d : Disjoint X Y) (c : X ∪ Y = univ) (i : Injective f) :
    ∃ x ∈ X, ∃ y ∈ Y, ∀ z, z ≠ x → z ≠ y →
      (f z < f x ∧ f z < f y) ∨ (f x < f z ∧ f y < f z) := by
  classical
  let P := fun a => ∃ x ∈ X, ∃ y ∈ Y, distance (f x) (f y) = a
  obtain ⟨u,h⟩ := m
  obtain ⟨v,k⟩ := n
  have a : ∃ a, P a := ⟨_,u,h,v,k,rfl⟩
  obtain ⟨x,r,y,s,e⟩ := Nat.find_spec a
  have xy := i.ne (show x ≠ y from fun h => disjoint_left.mp d (h ▸ r) s)
  refine ⟨x,r,y,s,fun z b g => ?_⟩
  have zx := i.ne b
  have zy := i.ne g
  rcases (c.symm.subset (mem_univ z)) with l|l
  · have t := Nat.find_min' a (show P (distance (f z) (f y)) from ⟨z,l,y,s,rfl⟩)
    unfold distance at e t
    omega
  have t := Nat.find_min' a (show P (distance (f x) (f z)) from ⟨x,r,z,l,rfl⟩)
  unfold distance at e t
  omega

end
end Tame.Cut

end
