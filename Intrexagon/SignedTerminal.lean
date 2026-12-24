module

public import Intrexagon.PrefixSafe

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {a b c d p t i j w δ L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {D Q P I : Set ℝ}
  {f : ℝ → Strip} {F : Set Strip} {M : Strip ≃ₜ Strip}

theorem TerminalB.signed_motion (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (a : ∀ x ∈ closure Q, x ∈ D ∧ x ∈ Icc L b)
    (op : ∀ x ∈ Q, x < b) (c : ∀ i ∈ P, i ∈ D ∧ i ∈ Ioc b R)
    (endP : ClosingEdge f P Q b F)
    (inc : ∀ i ∈ P, Icc d i ⊆ D)
    (tk : Pieces (Chord.image J K p) I P Q) (u : LowerBy (Chord.image J K p) f I)
    (cf : IsClosed F) (pδ : 0 < δ) (away : ∀ i ∈ marked J K p m P Q, f i ∉ F)
    (low : ∀ j ∈ Q, ∀ i ∈ P, Signed m (ordinate J K p i) → Bond J K p j i → f j ∉ F) :
    ∃ M, Cleared M f I P Q {y | Signed m y} F δ := by
  have a0 (j) (mj : j ∈ Q) : j ∈ Ico L b ∧ front J K p j := by
    have y := (a _ (subset_closure mj)).2
    exact ⟨⟨y.1,op j mj⟩,r.live _ ⟨y.1,y.2.trans (B.lt.le.trans dr)⟩⟩
  have c0 (i) (mi : i ∈ P) : i ∈ Ioc b R ∧ front J K p i := by
    have y := (c _ mi).2
    exact ⟨y,r.live _ ⟨lb.trans y.1.le,y.2⟩⟩
  by_cases one : Solo J K p L b d m
  · obtain ⟨M,h,_⟩ := B.solo_motion r v lb dr a op c tk u cf pδ away one
    refine ⟨M,h.finish ?_⟩
    intro i mi j mj lt e y
    have f0 := Bond.of_lower u (tk.first mi) (tk.last mj) (c0 _ mi).2 (a0 _ mj).2 lt e
    change Signed m (f i).2.2 at y
    rw [u.fixed (tk.first mi)] at y
    exact ⟨⟨mi,j,mj,f0.lt,f0.same.symm⟩,y⟩
  unfold Solo at one
  push Not at one
  obtain ⟨sg,full,no⟩ := one
  obtain ⟨z,fin⟩ := final_exists (B.active.act rfl sg.1).gap
  obtain ⟨w,⟨dw,_⟩,split,pref⟩ := B.split_after r v lb dr sg full fin a op c inc
  obtain ⟨M,h⟩ := B.first_moves r v lb dr a op c tk u cf (half_pos pδ) (fun _ mi => away _ mi.1) dw
  apply h.complete u tk sg.1 a0 c0 endP (B.lt.trans_le dw) rfl B.active.bond.high
    split pref (no z fin) cf pδ
  rintro j ⟨mj,i,mi,_,y,bond⟩
  exact low j mj i mi (y.symm ▸ sg.1) bond

end
end Tame.Level

end
