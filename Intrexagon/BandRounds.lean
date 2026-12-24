module

public import Intrexagon.BandDrop

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

structure Advance {ι : Type*} (D : Set Z) (R : ι → ι → Prop) (E F : ι → Set Z) : Prop where
  fewer : ∀ x, active R F x ⊆ active R E x
  move : ∀ i, ∃ G, Move D (E i) (F i) {x | i ∈ active R F x} G

def Renewable {ι : Type*} (D : Set Z) (R : ι → ι → Prop) (P : (ι → Set Z) → Prop) :=
  ∀ E, Field D E → P E → ∃ W, Layout D R E W ∧ ∀ F, Respects D W E F → P F

variable {ι : Type*} {R : ι → ι → Prop} {D T K : Set Z} {u : Z} {E F H : ι → Set Z}
  {W : ι → Set (Set Z)} {i j : ι} {G M : Z ≃ₜ Z}
variable {P : (ι → Set Z) → Prop}

theorem Advance.refl (D : Set Z) (R : ι → ι → Prop) (E : ι → Set Z) : Advance D R E E :=
  ⟨fun _ => Subset.rfl,fun _ => ⟨_,Move.refl _ _ _⟩⟩

theorem Advance.trans (a : Advance D R E F) (b : Advance D R F H) : Advance D R E H := by
  refine ⟨fun x => (b.fewer x).trans (a.fewer x),?_⟩
  intro i
  obtain ⟨G,g⟩ := a.move i
  obtain ⟨M,h⟩ := b.move i
  exact ⟨_,(g.restrict (fun x t => b.fewer x t)).trans h⟩

theorem Advance.sparse (a : Advance D R E F) (t : sparse D T R E) : sparse D T R F :=
  fun x m n => t x m (n.mono (a.fewer x))

theorem Respects.advance (f : Respects D W E F) (a : Layout D R E W) : Advance D R E F := by
  refine ⟨f.fewer a a.avoids,?_⟩
  intro i
  obtain ⟨G,g⟩ := f i
  refine ⟨G,g.restrict ?_⟩
  rintro x ⟨m,j,r,z⟩
  exact (common_side a (f.apart a.avoids) m r z).1

theorem Renewable.run [Finite ι] (w : Renewable D R P)
    (q : Graph.Thin T) (k : IsCompact K) (s : K ⊆ D) (d : Field D E)
    (t : sparse D T R E) (h : P E) {n : ℕ} (l : Limited R E K n) :
    ∃ F, Advance D R E F ∧ P F ∧ ∀ x ∈ K, active R F x = ∅ := by
  induction n generalizing E with
  | zero =>
    exact ⟨E,Advance.refl _ _ _,h,fun x m => (ncard_eq_zero).mp (Nat.eq_zero_of_le_zero (l x m))⟩
  | succ n ih =>
    obtain ⟨W,a,j⟩ := w _ d h
    obtain ⟨F,f,b⟩ := a.reduce d q t k s l
    have v := f.advance a
    obtain ⟨H,c,r,y⟩ := ih (f.field d) (v.sparse t) (j F f) b
    exact ⟨H,v.trans c,r,y⟩

theorem Renewable.clear [Finite ι] (w : Renewable D R P)
    (q : Graph.Thin T) (k : IsCompact K) (s : K ⊆ D) (d : Field D E)
    (t : sparse D T R E) (h : P E) :
    ∃ F, Advance D R E F ∧ P F ∧ ∀ i j, R i j → Disjoint (F i ∩ F j) K := by
  obtain ⟨F,v,z,b⟩ := w.run q k s d t h (n := Nat.card ι) (fun _ _ => ncard_le_card _)
  refine ⟨F,v,z,?_⟩
  intro i j r
  apply disjoint_left.mpr
  rintro x ⟨m,y⟩ n
  have u : i ∈ active R F x := ⟨m,j,r,y⟩
  rw [b x n] at u
  exact u

end
end Tame.Clear

end
