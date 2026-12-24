module

public import Intrexagon.CoatDouble

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {a : P} {r : ℝ}
    {F : (ℝ × P) ≃ₜ (ℝ × P)} {E : X ≃ₜ (ℝ × P)} {u : ℝ × P}
variable {S : Set X} {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] {h : Z → X}

theorem orient (s : ∀ x, Signed S f x) (u : LocalPlane S E x) :
    Oriented f E x ∨ Oriented (-f) E x := by
  have q : Nearby S f x := Eventually.of_forall s
  rcases q.unique (fun _ => u.two) u.nearby with t|t
  · exact Or.inl t
  exact Or.inr (t.mono fun y e => by simpa using congrArg Neg.neg e)

theorem oriented (s : ∀ x, Signed S f x) (u : LocalPlane S E x) :
    ∃ H : X ≃ₜ ℝ × P, Oriented f H x := by
  rcases orient s u with m|m
  · exact ⟨_,m⟩
  refine ⟨E.trans (Homeomorph.neg _),?_⟩
  filter_upwards [m] with y e
  change f y = dir (-(E y).1)
  rw [dir_flip,← e,Pi.neg_apply,neg_neg]

theorem border (s : ∀ x, Signed S f x) : skin f = S := by
  ext x
  exact ⟨fun z => by_contra (fun n => (s x).out n z),fun h => ((s x).1 h).1⟩

theorem opens (s : ∀ x, Signed S f x) : IsOpen {x | 0 < f x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y m
  have n : y ∉ S := fun t => (show 0 < f y from m).ne' ((s y).1 t).1
  filter_upwards [((s y).2 n).2] with u e
  exact show 0 < f u by rw [e]; exact m

theorem exist_full [ProperSpace P] [T2Space X] (p : Flat S P)
    (s : ∀ x, Signed S f x) (c : Continuous h) (i : Injective h) (m : range h = S) :
    ∃ A : Layer f, Full A h := by
  have k : IsCompact (skin f) := by rw [border s,← m]; exact isCompact_range c
  obtain ⟨A,w⟩ := cover k.isClosed k (by
    intro y t
    have z : f y = 0 := t
    rw [border s] at t
    obtain ⟨E,q⟩ := p _ t
    obtain ⟨H,b⟩ := oriented s q
    obtain ⟨A,r,_⟩ := b.layer z
    exact ⟨_,r⟩)
  have e := m.trans (border s).symm
  exact ⟨A,c,i,e,fun u => w _ (by rw [← e]; exact mem_range_self u)⟩

theorem surround [ProperSpace P] [T2Space X] (p : Flat S P)
    (s : ∀ x, Signed S f x) (c : Continuous h) (i : Injective h) (m : range h = S)
    (J : Layer f) : ∃ (A : Layer f) (B : Layer (-f)) (k : IsClosed (skin f)),
      Full (add J A k) h ∧ Full B h ∧ Brown.Collar (span (add J A k) B h) := by
  obtain ⟨A,t⟩ := exist_full p s c i m
  obtain ⟨B,q⟩ := exist_full p (fun x => (s x).neg) c i m
  have z : IsClosed (skin f) := by rw [border s,← m]; exact (isCompact_range c).isClosed
  have r : Full (add J A z) h :=
    ⟨c,i,t.onto,fun x => add_pos_of_nonneg_of_pos (J.pos _) (t.pos x)⟩
  have v := opens (fun x => (s x).neg)
  simp only [Pi.neg_apply,neg_pos] at v
  exact ⟨A,B,z,r,q,span_collar r q v (opens s)⟩

end
end Tame.Coat

end
