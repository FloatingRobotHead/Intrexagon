module

public import Intrexagon.FreeBands

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

structure BandMove (f : ℝ → Strip) (b : ℝ) (P Q : Set ℝ) (F S : Set Strip)
    (δ : ℝ) (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  small : Stack.Small M δ
  fixed : EqOn M id F
  support : ∀ x ∉ S, M x = x
  stop : ∀ x : Strip, δ ≤ dist x.2 (f b).2 → M x = x
  other : EqOn (M ∘ f) f (insert b Q)
  order : ∀ i ∈ P, f i ∈ S → ∀ j ∈ insert b Q,
    (M (f i)).2 = (f j).2 → (M (f i)).1 ≤ (f j).1

structure Slice (f : ℝ → Strip) (A b C : ℝ) (P Q : Set ℝ) (F : Set Strip)
    (l r : ℝ) : Prop where
  lower : (f b).1 < l
  width : l < r
  left : MissHeight f (Icc A C) (f b).2 l
  right : MissHeight f (Icc A C) (f b).2 r
  safe : ∀ x : Strip, x ∈ band l r → x ∉ F
  high : ∀ j ∈ Q, (f j).2 = (f b).2 → r < (f j).1

def BandMoves : Prop :=
  ∀ {f A b C P Q F l r}, Site f A b C P Q F → WholeBefore f P Q →
    Slice f A b C P Q F l r → ∀ δ > 0, ∃ M, BandMove f b P Q F (band l r) δ M

variable {A b C e i j z δ : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {M : Strip ≃ₜ Strip}

theorem Ladder.slice (d : Ladder f (Icc A C) b z) (k : Ceiling f A b C P Q F z) (n : ℕ) :
    Slice f A b C P Q F (d.level (n+1)) (d.level n) :=
  ⟨d.above _,d.anti (Nat.lt_succ_self _),d.free _,d.free _,
    fun x a => k.safe x ((d.above _).trans a.1).le (a.2.le.trans (d.cap _)),
    fun _ m eq => (d.cap n).trans_lt (k.above _ m eq)⟩

theorem assemble (moves : BandMoves) : UpperRepair := by
  intro f A b C P Q F h ord hit δ pos
  obtain ⟨z,k⟩ := ceiling h ord hit
  obtain ⟨d⟩ := ladder h k
  choose G g using fun n => moves h ord (d.slice k n) _
    (lt_min pos (sub_pos.mpr (d.above n)))
  have sep : Separate d.bands G := by
    refine ⟨d.disjoint,fun n => (g n).support,?_⟩
    intro ε pe
    filter_upwards [d.limit.eventually (gt_mem_nhds (lt_add_of_pos_left (f b).1 pe))] with n m
    exact fun x => ((g n).small x).trans ((min_le_right _ _).trans_lt (sub_lt_iff_lt_add.mpr m))
  obtain ⟨M,a,on,off⟩ := sep.assemble fun n => (g n).approx
  have same (j) (mj : j ∈ insert b Q) : M (f j) = f j := by
    by_cases z : ∃ n, f j ∈ d.bands n
    · obtain ⟨n,m⟩ := z
      exact (on n _ m).trans ((g n).other mj)
    exact off _ (not_exists.mp z)
  refine ⟨M,a,?_,?_,?_,?_⟩
  · intro x
    by_cases z : ∃ n, x ∈ d.bands n
    · obtain ⟨n,m⟩ := z
      rw [on n _ m]
      exact ((g n).small x).trans_le (min_le_left _ _)
    rw [off _ (not_exists.mp z),dist_self]
    exact pos
  · intro x hx
    by_cases z : ∃ n, x ∈ d.bands n
    · obtain ⟨n,m⟩ := z
      exact (on n _ m).trans ((g n).fixed hx)
    exact off _ (not_exists.mp z)
  · intro x hx
    by_cases z : ∃ n, x ∈ d.bands n
    · obtain ⟨n,m⟩ := z
      exact (on n _ m).trans ((g n).stop x ((min_le_left _ _).trans hx))
    exact off _ (not_exists.mp z)
  intro i mi j mj eq
  simp only [Function.comp_apply,same j mj] at eq ⊢
  rcases mi with rfl|mi
  · rw [same _ (mem_insert _ _)] at eq ⊢
    rcases mj with rfl|mj
    · exact le_rfl
    exact (k.high.trans (k.above _ mj eq.symm)).le
  by_cases e : ∃ n, f i ∈ d.bands n
  · obtain ⟨n,m⟩ := e
    rw [on n _ m] at eq ⊢
    exact (g n).order i mi m j mj eq
  rw [off _ (not_exists.mp e)] at eq ⊢
  rcases mj with rfl|mj
  · exact le_of_not_gt fun lt => e (d.cover (h.tk.first mi) eq lt (k.below _ mi eq))
  exact ord _ mi _ mj eq

theorem repair (moves : BandMoves) : TipRepair := reduce (assemble moves)

end
end Tame.Tip

end
