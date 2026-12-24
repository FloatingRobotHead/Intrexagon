module

public import Intrexagon.UpperData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b d i j k x y L l r : ℝ} {f g : ℝ → Strip} {P V : Set ℝ}
  {δ ε : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
open Engulf

def Unblocked (f : ℝ → Strip) (L b t : ℝ) :=
  (f t).2 ∉ ErrorFootprint f (Ioo b t) (Ico L b)

def Prepares (f : ℝ → Strip) (P : (ℝ → Strip) → Prop) :=
  ∀ ε > 0, ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M ε ∧ EqOn M id abovePlane ∧
    P (M ∘ f)

theorem Pending.unblock (h : Pending J K p f L b t) (dust : Graph.CleanPlane J K p)
    (w : ∀ i ∈ Ioo b t, (f i).2 = (f t).2 →
      (∃ j ∈ Icc L b, (f j).2 = (f t).2 ∧ (f j).1 < (f i).1) →
      ∃ V ∈ 𝓝 i, SkyAt f L b t t {t} V) :
    Prepares f (fun g => Pending J K p g L b t ∧ Unblocked g L b t) := by
  intro ε a
  obtain ⟨δ,p,l⟩ := exists_between (lt_min (dist_pos.mpr h.apart.symm) (half_pos a))
  obtain ⟨far,sm⟩ := lt_min_iff.mp l
  obtain ⟨M,g,fixed,marks,rigid⟩ := solo_repair (F := abovePlane) (b:=t) (l:=b) (r:=t) (X:={t})
    h.open_pieces (h.errors dust) h.thin ⟨rfl,singleton_subset_iff.mpr h.marks.1⟩ p
    (fun mi _ _ => mi) (fun i mi y j mj e lt => w i mi y ⟨j,Ico_subset_Icc_self mj,e,lt⟩)
  have step : LocalStep f L b t M :=
    ⟨g.height,g.thin,marks t rfl,LocalStep.near_cut g.fixed far,rigid⟩
  exact ⟨M,g.approx,fun x => (wall_small g.fixed g.height p x).trans (by linarith),
    fixed,h.next step dust,g.clear⟩

end
end Tame.Level

end
