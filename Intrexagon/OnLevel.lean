module

public import Intrexagon.Vary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Filter Topology Set Metric Placed Horizontal
noncomputable section

def Moves (J : Camera) (K : Knot) (p t x z s : ℝ) :=
  ∀ ε > 0, ∃ v u y, 0 < v ∧ v < ε ∧ dist u t < ε ∧ dist y z < ε ∧
    AtPlane J K p u (x+s*v) y

def Free (J : Camera) (K : Knot) (p t x z : ℝ) :=
  ∀ S ∈ 𝓝 t, Movable (sites J K p S) (x,z)

variable {J : Camera} {K : Knot} {p t x z s q r y : ℝ}

theorem Free.both (h : Free J K p t x z) :
    Moves J K p t x z (-1) ∧ Moves J K p t x z 1 := by
  constructor <;> intro ε pos
  · obtain ⟨b,nb,⟨u,hu,atB⟩,lt⟩ := frequently_iff.mp
      (h _ (ball_mem_nhds t pos)).1 (ball_mem_nhds (x,z) pos)
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at nb
    refine ⟨x-b.1,u,b.2,sub_pos.mpr lt,?_,hu,nb.2,?_⟩
    · simpa only [dist_comm b.1 x,Real.dist_eq,abs_of_pos (sub_pos.mpr lt)] using nb.1
    · rw [show x+ -1*(x-b.1) = b.1 by ring]
      exact atB
  · obtain ⟨b,nb,⟨u,hu,atB⟩,lt⟩ := frequently_iff.mp
      (h _ (ball_mem_nhds t pos)).2 (ball_mem_nhds (x,z) pos)
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at nb
    refine ⟨b.1-x,u,b.2,sub_pos.mpr lt,?_,hu,nb.2,?_⟩
    · simpa only [Real.dist_eq,abs_of_pos (sub_pos.mpr lt)] using nb.1
    · rw [show x+1*(b.1-x) = b.1 by ring]
      exact atB

structure Motion (J : Camera) (K : Knot) (p t x z s : ℝ) (v : ℕ → ℝ) where
  u : ℕ → ℝ
  h : ℕ → ℝ
  time : Tendsto u atTop (𝓝 t)
  height : Tendsto h atTop (𝓝 z)
  mark : ∀ n, AtPlane J K p (u n) (x+s*v n) (h n)

def Small (v : ℕ → ℝ) := Tendsto v atTop (𝓝 0) ∧ ∀ n, 0 < v n

theorem Moves.choose (m : Moves J K p t x z s) (w : ℕ → ℝ) (pw : ∀ n, 0 < w n) :
    ∃ v, Small v ∧ Nonempty (Motion J K p t x z s (fun n => v n * w n)) := by
  choose u j b pu lu tj zb e using fun n => m (min (scale n) (scale n*w n))
    (lt_min (scale_pos n) (mul_pos (scale_pos n) (pw n)))
  let v n := u n / w n
  have pos n : 0 < v n := div_pos (pu n) (pw n)
  refine ⟨v,⟨scale_tendsto (fun n => ?_),pos⟩,⟨j,b,scale_tendsto (fun n => (lt_min_iff.mp (tj n)).1),
    scale_tendsto (fun n => (lt_min_iff.mp (zb n)).1),?_⟩⟩
  · rw [Real.dist_eq,sub_zero,abs_of_pos (pos n)]
    exact (div_lt_iff₀ (pw n)).mpr (lt_min_iff.mp (lu n)).2
  · intro n
    dsimp only [v]
    rw [div_mul_cancel₀ _ (pw n).ne']
    exact e n

theorem Moves.single (m : Moves J K p t x z s) :
    ∃ w, Small w ∧ Nonempty (Motion J K p t x z s w) := by
  simpa only [mul_one] using m.choose (fun _ => 1) (fun _ => one_pos)

theorem Moves.pair (m : Moves J K p t x z s) (b : Moves J K p q x y r) :
    ∃ w v, Small w ∧ Small v ∧ Nonempty (Motion J K p t x z s w) ∧
      Nonempty (Motion J K p q x y r (fun n => v n*w n)) := by
  obtain ⟨w,sm,mm⟩ := m.single
  obtain ⟨v,sv,mb⟩ := b.choose w sm.2
  exact ⟨w,v,sm,sv,mm,mb⟩

end
end Tame.Level

end
