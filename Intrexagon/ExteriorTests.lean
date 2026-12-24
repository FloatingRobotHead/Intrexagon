module

public import Intrexagon.LowSelection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode} {f : ℝ → Strip}
variable {s : Bool} {h : ℝ → ℝ}
variable {α : Bool} {duty : ℝ → Option Bool}
variable {θ : Bool}

variable {flag : Bool}
variable (q : AtRight J K p m k L a l t r R)
variable (w0 : TurnPlan J K p k L a l t r R α θ flag duty)
variable (u : AfterFirst J K p k L l t r R f α θ duty)
include q w0 u

theorem AfterFirst.rule (x : MClash f k L l r R i j) (h : j < r ∨ flag = false)
    (v : Assigned t α duty i s) : ¬ Access J K p k s j i := by
  obtain ⟨b,e⟩ := q.read_pair u.toCurrent x
  rcases x.last with a|a
  · exact w0.labels.basic.rule x.first e v a b
  exact q.full_rule (w0.full (h.resolve_left a.1.not_gt)) (w0.labels.seen x.first e v)
    i x.first j a b e

omit w0 in
theorem AfterFirst.mark (x : MClash f k L l r R i j)
    (v : Nearer J K p l r j) : Eligible J K p l t r i := by
  have h := (q.read_pair u.toCurrent x).1
  exact .inr (.inl fun e => v.off (h.same.trans e))

omit w0 in
theorem AfterFirst.assigned (h : Labels J K p k L l t r R α duty)
    (x : MClash f k L l r R i j) (v : Nearer J K p l r j) : Assigned t α duty i θ := by
  obtain ⟨s,b⟩ := q.pick h.basic u.toCurrent x
  rwa [u.chosen i j x (u.mark q x v) s b] at b

theorem AfterFirst.local_pair (x : MClash f k L l r R i j) (h : j < r ∨ flag = false)
    (v : Nearer J K p l r j) :
    Leans f k (Ioo l r) i θ ∧ Leans f k (wings L l r R) j (!θ) := by
  have a := u.assigned q w0.labels x v
  exact (u.inner i x.first (q.read_pair u.toCurrent x).2 θ a).both
    (u.outer j (q.ranks.tk.last x.last) _) (u.rule q w0 x h a)

theorem AfterFirst.local_low (x : MClash f k L l r R i j) (h : j < r ∨ flag = false)
    (v : Nearer J K p l r j) : DownOK f k (Ioo l r) (wings L l r R) j θ := by
  intro y my b
  refine ⟨?_,(u.local_pair q w0 x h v).2⟩
  by_cases m : y ∈ Ioo l r
  · exact (u.local_pair q w0 (x.otherHigh b m) h v).1
  rcases middle_boundary my m with a|a
  · subst y
    exact (v.off (q.read_high u.toCurrent x my b).1.same).elim
  obtain rfl := mem_singleton_iff.mp a
  exact u.atRight θ w0.quiet

theorem AfterFirst.full_low (x : MClash f k L l r R i j) (z : OnRight r flag j) :
    DownOK f k (Ioo l r) (wings L l r R) j (!θ) := by
  obtain ⟨b,e⟩ := q.read_pair u.toCurrent x
  have mj := x.last.resolve_left fun a => (a.2.trans q.frame.gap).not_gt z.1
  have d := w0.whole z.2 i x.first j mj b e
  intro y my v
  obtain ⟨n,h⟩ := d y my (q.read_high u.toCurrent x my v).1
  exact ⟨u.uniform y my h,(u.outer j (q.ranks.tk.last x.last) _).down n⟩

theorem AfterFirst.low_plan :
    SelectPlan f (Ioo l r) (wings L l r R) k (LowTarget J K p l r flag)
      (lowDuty J K p l r flag θ) := by
  intro i mi j mj b y
  have x : MClash f k L l r R i j := ⟨mi,mj,b,y⟩
  have a := lowDuty_off (J := J) (K := K) (p := p) (flag := flag) (θ := θ) mi
  by_cases z : OnRight r flag j
  · have d := lowDuty_all (J := J) (K := K) (p := p) (l := l) (θ := θ) z
    exact .inl ⟨!θ,by simp [a],by simp [d.self_of_nhds],
      .inr ⟨d,(u.full_low q w0 x z).germ u.ranks mj x.low⟩⟩
  by_cases v : Nearer J K p l r j
  · have h := remaining_side mj q.frame.gap z
    have d := lowDuty_local (θ := θ) mj (q.read_pair u.toCurrent x).1.low h v
    exact .inl ⟨θ,by simp [a],by simp [d.self_of_nhds],
      .inr ⟨d,(u.local_low q w0 x h v).germ u.ranks mj x.low⟩⟩
  have n : ¬ LowTarget J K p l r flag i j := not_or.mpr ⟨z,v⟩
  exact .inr ⟨n,a,lowDuty_skip n⟩

end
end Tame.Level

end
