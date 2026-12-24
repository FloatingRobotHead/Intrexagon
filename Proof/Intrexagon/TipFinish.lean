module

public import Intrexagon.EndpointRoom

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def OpenMotion (f : ℝ → Strip) (A C : ℝ) (P Q : Set ℝ) (F : Set Strip) :=
  ∀ δ > 0, ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧ EqOn M id F ∧
    WholeBefore (M ∘ f) P Q ∧ (∀ v, Thin (M ∘ f) (Icc A C) v)

def ClosedMotion (f : ℝ → Strip) (A b C : ℝ) (F : Set Strip) :=
  ∀ δ > 0, ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧ EqOn M id F ∧
    EitherOrder (M ∘ f) (Icc A b) (Icc b C)

def OrderedMotion (f : ℝ → Strip) (P Q : Set ℝ) (F : Set Strip) :=
  ∀ δ > 0, ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧ EqOn M id F ∧
    WholeBefore (M ∘ f) P Q

def TipRepair : Prop :=
  ∀ {f A b C e P Q F}, HalfFrame f A b C e P Q F → WholeBefore f P Q →
    OrderedMotion f (insert b P) (insert b Q) F

variable {A b C e p L t R ε : ℝ} {P Q : Set ℝ} {f : ℝ → Strip}
  {F : Set Strip} {J : Camera} {K : Knot}

theorem fixed_trans {M N : Strip ≃ₜ Strip} (g : EqOn M id F) (h : EqOn N id F) :
    EqOn (M.trans N) id F := by
  intro x a
  change N (M x) = x
  rw [g a]
  exact h a

theorem HalfFrame.finish_ordered (h : HalfFrame f A b C e P Q F) (tip : TipRepair)
    (w : OpenMotion f A C P Q F) : OrderedMotion f (insert b P) (insert b Q) F := by
  obtain ⟨η,ηp,z⟩ := h.stable
  intro δ d
  obtain ⟨M,a,s,fix,m,t⟩ := w _ (lt_min (half_pos d) ηp)
  have h' := z M (fun x => (s x).trans_le (min_le_right _ _)) fix t
  obtain ⟨N,a',s',fix',c⟩ := tip h' m _ (half_pos d)
  exact ⟨M.trans N,a.trans a',small_pair (fun x => (s x).trans_le (min_le_left _ _)) s',
    fixed_trans fix fix',c⟩

theorem HalfFrame.finish (h : HalfFrame f A b C e P Q F) (tip : TipRepair)
    (w : OpenMotion f A C P Q F) : ClosedMotion f A b C F := by
  intro δ d
  obtain ⟨M,a,s,fix,o⟩ := h.finish_ordered tip w δ d
  refine ⟨M,a,s,fix,?_⟩
  rcases h.div with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rw [insert_right_Ico h.cut.1.le,insert_left_Ioc h.cut.2.le] at o
  · exact Or.inl o
  exact Or.inr o

theorem ClosedMotion.left (h : ClosedMotion f L b t abovePlane) : MoveLeft f L b t := by
  intro δ d
  obtain ⟨M,a,s,g,z⟩ := h δ d
  exact ⟨M,a,s,fun _ e => g e,z⟩

theorem ClosedMotion.right (h : ClosedMotion f t b R belowPlane) : MoveRight f t b R := by
  intro δ d
  obtain ⟨M,a,s,g,z⟩ := h δ d
  exact ⟨M,a,s,fun _ e => g e,z⟩

theorem SignedCut.line (h : SignedCut J K p .straight A b C P Q f F)
    (fr : HalfFrame f A b C e P Q F) : OpenMotion f A C P Q F := by
  intro δ d
  obtain ⟨M,a,s,g,z,y⟩ := h.motion.line d
  exact ⟨M,a,s,g,z,y _ _ Subset.rfl fr.thin⟩

theorem TipRepair.straight (tip : TipRepair) (v : Survey J K p t .straight) (sp : Split J K p) :
    GuardMotions J K p t .straight := by
  constructor
  · intro L R ε f b r u _ hb g
    obtain ⟨P,Q,h⟩ := g.signed r v sp u hb
    have frame := h.left_frame r v u sp hb
    exact (frame.finish tip (h.line frame)).left
  intro L R ε f b r u _ hb g
  obtain ⟨P,Q,h⟩ := g.signed r v sp u hb
  have frame := h.right_frame r v u sp hb
  exact (frame.finish tip (h.line frame)).right

end
end Tame.Level

end
