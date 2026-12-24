module

public import Intrexagon.Layer
public import Intrexagon.TwoPlanes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Turn Metric Ray
noncomputable section

def trace (G : Space ≃ₜ Strip) (K : Knot) : ℝ → Strip := G ∘ K.curve

def Chunk (k : ℝ → Strip) (P : Set ℝ) := (k '' P) ∩ closedBall (0:Strip) 1

def Before (k : ℝ → Strip) (P Q : Set ℝ) : Prop :=
  ∀ i ∈ P, ∀ j ∈ Q, ‖k i‖ ≤ 1 → ‖k j‖ ≤ 1 → (k i).2 = (k j).2 → (k i).1 ≤ (k j).1

structure Division (k : ℝ → Strip) (L a b R : ℝ) (P Q : Set ℝ) : Prop where
  cp : IsCompact P
  cq : IsCompact Q
  cover : P ∪ Q = Icc L a ∪ Icc b R
  disj : Disjoint P Q
  pm : Before k P (Icc a b)
  mq : Before k (Icc a b) Q
  pq : Before k P Q

structure Window (k : ℝ → Strip) (L a b R : ℝ) : Prop where
  la : L < a
  ab : a < b
  br : b < R
  len : R < L + 1
  inner : ∀ i ∈ Icc a b, ‖k i‖ < 1
  ends : ∀ i ∈ Icc L R, ‖k i‖ ≤ 1 → |(k i).1| < 1
  remote : ∀ i ∈ Icc R (L+1), 1 < ‖k i‖

variable {k : ℝ → Strip} {P Q : Set ℝ} {K : Knot} {G : Space ≃ₜ Strip} {L a b R : ℝ}

theorem Chunk.mem {p : Strip} : p ∈ Chunk k P ↔ p ∈ k '' P ∧ ‖p‖ ≤ 1 := by
  simp [Chunk,mem_closedBall]

theorem Chunk.compact (ck : Continuous k) (cp : IsCompact P) : IsCompact (Chunk k P) :=
  (cp.image ck).inter_right isClosed_closedBall

theorem Before.under (h : Before k P Q) : Under (Chunk k P) (Chunk k Q) := by
  intro p hp q hq
  obtain ⟨⟨i,hi,rfl⟩,bi⟩ := Chunk.mem.mp hp
  obtain ⟨⟨j,hj,rfl⟩,bj⟩ := Chunk.mem.mp hq
  exact h i hi j hj bi bj

theorem Window.inside (w : Window k L a b R) : Icc a b ⊆ Icc L R :=
  Icc_subset_Icc w.la.le w.br.le

theorem Window.ends_inside (w : Window k L a b R) : Icc L a ∪ Icc b R ⊆ Icc L R :=
  union_subset (Icc_subset_Icc le_rfl (w.ab.trans w.br).le)
    (Icc_subset_Icc (w.la.trans w.ab).le le_rfl)

theorem Window.bound (w : Window k L a b R) (s : P ⊆ Icc L R) :
    ∀ p ∈ Chunk k P, |p.1| < 1 := by
  intro p hp
  obtain ⟨⟨i,hi,rfl⟩,bi⟩ := Chunk.mem.mp hp
  exact w.ends i (s hi) bi

theorem trace_inj (G : Space ≃ₜ Strip) (K : Knot) (h : R < L+1) :
    InjOn (trace G K) (Icc L R) := by
  intro i hi j hj e
  have eq : K.curve i = K.curve j := G.injective e
  rcases lt_trichotomy i j with ij|ij|ji
  · exact False.elim (knot_distinct K ij (by linarith [hi.1,hj.2]) eq)
  · exact ij
  · exact False.elim (knot_distinct K ji (by linarith [hj.1,hi.2]) eq.symm)

theorem Division.sub (d : Division k L a b R P Q) (w : Window k L a b R) :
    P ∪ Q ⊆ Icc L R := d.cover ▸ w.ends_inside

theorem Division.layers (d : Division k L a b R P Q) (w : Window k L a b R)
    (ck : Continuous k) (inj : InjOn k (Icc L R)) :
    Layers (Chunk k P) (Chunk k (Icc a b)) (Chunk k Q) := by
  refine ⟨Chunk.compact ck d.cp,Chunk.compact ck isCompact_Icc,Chunk.compact ck d.cq,
    w.bound (subset_union_left.trans (d.sub w)),?_,
    w.bound (subset_union_right.trans (d.sub w)),d.pm.under,d.mq.under,d.pq.under,?_⟩
  · rintro _ ⟨⟨i,hi,rfl⟩,_⟩
    exact w.inner i hi
  · apply disjoint_left.mpr
    rintro _ ⟨⟨i,hi,rfl⟩,_⟩ ⟨⟨j,hj,e⟩,_⟩
    have eq := inj (d.sub w (Or.inr hj)) (d.sub w (Or.inl hi)) e
    exact disjoint_left.mp d.disj hi (eq ▸ hj)

end
end Tame.Stack

end
