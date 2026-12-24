module

public import Intrexagon.EnvelopeAvoid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def Protects (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (P Q : Set ℝ)
    (M : Strip ≃ₜ Strip) (f : ℝ → Strip) :=
  ∀ i ∈ P, ∀ j ∈ Q, Bond J K p j i → ¬ Signed m (ordinate J K p i) →
    (M : Strip → Strip) =ᶠ[𝓝 (f i)] id ∧ (M : Strip → Strip) =ᶠ[𝓝 (f j)] id

variable {b d p t i j w δ L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {D Q P I : Set ℝ}
  {f : ℝ → Strip} {F : Set Strip} {M : Strip ≃ₜ Strip}

theorem CutSetup.to_marked (h : CutSetup J K p L t R b d m D I P Q f)
    (mi : i ∈ P) (mj : j ∈ Q) (lt : (f j).1 < (f i).1) (e : (f i).2 = (f j).2)
    (y : Signed m (f i).2.2) : i ∈ marked J K p m P Q := by
  have f0 := Bond.of_lower h.lower (h.tk.first mi) (h.tk.last mj)
    (h.high mi) (h.low (subset_closure mj)) lt e
  rw [h.lower.fixed (h.tk.first mi)] at y
  exact ⟨⟨mi,j,mj,f0.lt,f0.same.symm⟩,y⟩

theorem CutSetup.plane_phase (h : CutSetup J K p L t R b d .plane D I P Q f)
    (cf : IsClosed F) (pδ : 0 < δ) (away : ∀ i ∈ marked J K p .plane P Q, f i ∉ F)
    (low : ∀ j ∈ Q, ∀ i ∈ P, Signed .plane (ordinate J K p i) → Bond J K p j i → f j ∉ F) :
    ∃ M, Cleared M f I P Q {y | Signed .plane y} (F ∪ envelope f (ordinaryErrors J K p P Q)) δ := by
  let U := F ∪ envelope f (ordinaryErrors J K p P Q)
  have cu : IsClosed U := cf.union (envelope_closed _ _)
  by_cases one : Solo J K p L b d .plane
  · have out : ∀ i ∈ marked J K p .plane P Q, f i ∉ U := fun _ z =>
      not_or.mpr ⟨away _ z,h.avoid_high z (Or.inl one)⟩
    obtain ⟨M,z,_⟩ := h.B.solo_motion h.r h.v h.lb h.dr h.prev h.earlier h.next h.tk h.lower
      cu pδ out one
    exact ⟨M,z.finish (fun _ mi _ mj => h.to_marked mi mj)⟩
  unfold Solo at one
  push Not at one
  obtain ⟨sg,full,no⟩ := one
  obtain ⟨z,fin⟩ := final_exists (h.B.active.act rfl sg.1).gap
  obtain ⟨w,⟨dw,_⟩,split,pref⟩ := h.B.split_after h.r h.v h.lb h.dr sg full fin h.prev
    h.earlier h.next h.inc
  have out : ∀ i ∈ firstMoves J K p .plane P Q w (ordinate J K p b), f i ∉ U := by
    intro i mi
    exact not_or.mpr ⟨away _ mi.1,h.avoid_high mi.1
      (Or.inr (mi.2.imp_left (fun l => dw.trans l.le)))⟩
  obtain ⟨M,g⟩ := h.B.first_moves h.r h.v h.lb h.dr h.prev h.earlier h.next h.tk h.lower
    cu (half_pos pδ) out dw
  have eq := signed_plane sg.1
  have mode := no z fin
  apply g.complete h.lower h.tk sg.1
    (fun _ e => ⟨⟨(h.prev _ (subset_closure e)).2.1,h.earlier _ e⟩,h.low (subset_closure e)⟩)
    (fun _ e => ⟨(h.next _ e).2,h.high e⟩) (simple_edge h.endP) (h.B.lt.trans_le dw) rfl
    h.B.active.bond.high split pref mode cu pδ
  rw [eq] at pref mode ⊢
  intro j mj
  refine not_or.mpr ⟨?_,h.avoid_low pref mode mj⟩
  obtain ⟨u,i,mi,_,y,f0⟩ := mj
  exact low j u i mi (Or.inl y) f0

theorem CutSetup.protected_motion (h : CutSetup J K p L t R b d m D I P Q f)
    (cf : IsClosed F) (pδ : 0 < δ) (away : ∀ i ∈ marked J K p m P Q, f i ∉ F)
    (low : ∀ j ∈ Q, ∀ i ∈ P, Signed m (ordinate J K p i) → Bond J K p j i → f j ∉ F) :
    ∃ M, Cleared M f I P Q {y | Signed m y} F δ ∧ Protects J K p m P Q M f := by
  cases m with
  | straight =>
    obtain ⟨M,g⟩ := h.B.signed_motion h.r h.v h.lb h.dr h.prev h.earlier h.next (simple_edge h.endP) h.inc
      h.tk h.lower cf pδ away low
    exact ⟨M,g,fun _ _ _ _ _ n => (n (Or.inr rfl)).elim⟩
  | plane =>
    obtain ⟨M,g⟩ := h.plane_phase cf pδ away low
    refine ⟨M,{g with fixed := g.fixed.mono subset_union_left},?_⟩
    intro i mi j mj b0 n
    have y : ordinate J K p i ≠ 0 := fun z => n (Or.inl z)
    have m0 : (i,j) ∈ closure (ordinaryErrors J K p P Q) :=
      subset_closure ⟨mi,mj,b0,y⟩
    have fix (x) (u : x ∈ traceOf f (ordinaryErrors J K p P Q)) (nz : x.2.2 ≠ 0) :
        (M : Strip → Strip) =ᶠ[𝓝 x] id :=
      (eventually_mem_set.mpr (envelope_mem u nz)).mono fun _ m => g.fixed (Or.inr m)
    exact ⟨fix _ (Or.inl ⟨(i,j),m0,rfl⟩) (by rw [h.lower.fixed (h.tk.first mi)]; exact y),
      fix _ (Or.inr ⟨(i,j),m0,rfl⟩) (by
        rw [h.lower.fixed (h.tk.last mj)]; exact b0.on.trans_ne y)⟩

end
end Tame.Level

end
