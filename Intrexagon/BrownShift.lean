module

public import Intrexagon.BrownTiles

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → V} {a b v x y : V} {r : ℝ}

def columns (a b v : V) := {z | (∃ n, z = a + node v n) ∨ ∃ n, z = b + node v n}

structure Slide (a b v : V) (H : V ≃ₜ V) : Prop where
  first : ∀ n, ∀ᶠ z in 𝓝 (a + node v n), H z = z - v
  second : ∀ n, ∀ᶠ z in 𝓝 (b + node v n), H z = z

variable {H : V ≃ₜ V}
namespace Slide
variable (s : Slide a b v H)
include s

theorem stepA (n : ℕ) : H (a + node v (n+1)) = a + node v n := by
  rw [(s.first _).self_of_nhds,node_succ]
  abel

theorem stepB (n : ℕ) : H (b + node v n) = b + node v n := (s.second _).self_of_nhds

theorem backward (z : V) (e : H z ∈ columns a b v) :
    (∃ n, z = a + node v (n+1)) ∨ ∃ n, z = b + node v n := by
  rcases e with ⟨n,m⟩|⟨n,m⟩
  · exact Or.inl ⟨_,H.injective (m.trans (s.stepA n).symm)⟩
  exact Or.inr ⟨_,H.injective (m.trans (s.stepB n).symm)⟩

theorem moves {z : V} (m : z ∈ columns a b v) (e : z ≠ a) : H z ∈ columns a b v := by
  rcases m with ⟨n,rfl⟩|⟨n,rfl⟩
  · cases n with
    | zero => exact (e (by rw [node_zero,add_zero])).elim
    | succ n => exact Or.inl ⟨n,s.stepA n⟩
  exact Or.inr ⟨n,s.stepB n⟩
end Slide

namespace Pinch
variable (p : Pinch f a b r) (h : 4*r < ‖v‖) (s : Slide a b v H)
include p h

theorem next_tile {n : ℕ} (m : dist y (node v (n+1)) < r) :
    row f v r (x - v) = y - v ↔ row f v r x = y := by
  let t := y - node v (n+1)
  have k : ‖t‖ < r := by rwa [dist_eq_norm] at m
  have e : y = t + node v (n+1) := (sub_add_cancel _ _).symm
  have d : y - v = t + node v n := by rw [e,node_succ]; abel
  conv_lhs => rw [d,p.copies h n k]
  conv_rhs => rw [e,p.copies h _ k,node_succ]
  simp only [sub_eq_iff_eq_add,add_assoc]

include s

open scoped Classical
def localMove (v : V) (H : V ≃ₜ V) (z : V) :=
  if H z = z then Homeomorph.refl V else Homeomorph.subRight v

omit [NormedSpace ℝ V] s in
theorem v_ne : v ≠ 0 := norm_pos_iff.mp (by linarith [p.pos])

theorem local_formula (z : V) (m : H z ∈ columns a b v) :
    ∀ᶠ t in 𝓝 z, localMove v H t = localMove v H z ∧
      ∀ x, row f v r (localMove v H z x) = H t ↔ row f v r x = t := by
  rcases s.backward z m with ⟨n,rfl⟩|⟨n,rfl⟩
  · have neq (y) (e : H y = y - v) : H y ≠ y :=
      fun u => v_ne p h (sub_eq_self.mp (e.symm.trans u))
    have l : dist (a + node v (n+1)) (node v (n+1)) < r := by
      rw [dist_eq_norm,add_sub_cancel_right]
      exact p.left
    filter_upwards [s.first _,isOpen_ball.mem_nhds (mem_ball.mpr l)] with t e d
    simp only [localMove,ite_eq_right (neq _ e),ite_eq_right (neq _ (s.first _).self_of_nhds)]
    exact ⟨trivial,fun x => by rw [e]; exact p.next_tile h (mem_ball.mp d)⟩
  filter_upwards [s.second n] with t e
  simp only [localMove,ite_eq_left e,ite_eq_left (s.stepB n)]
  exact ⟨trivial,fun x => by rw [e]; rfl⟩

def liftData [ProperSpace V] (p : Pinch f a b r) (h : 4*r < ‖v‖) (s : Slide a b v H) :
    Shift (row f v r) H (columns a b v) where
  onto := p.surj h
  cont := p.continuous h
  closed := (p.proper h).isClosedMap
  single _ n := p.single_row h _ (fun i e => n (.inl ⟨i,e⟩)) (fun i e => n (.inr ⟨i,e⟩))
  model := localMove v H
  match_fiber z m := ((p.local_formula h s z m).self_of_nhds).2
  near z m := (p.local_formula h s z m).mono fun _ u =>
    ⟨fun _ => u.1,fun x e => (u.2 x).mpr e⟩

end Pinch
end
end Tame.Brown

end
