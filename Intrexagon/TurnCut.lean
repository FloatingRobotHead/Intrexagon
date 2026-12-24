module

public import Intrexagon.IntervalCuts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {a b c p t k i j w δ L R A C : ℝ} {J : Camera} {K : Knot} {m : Mode} {P Q U V : Set ℝ}
  {f : ℝ → Strip} {F : Set Strip} {M : Strip ≃ₜ Strip}

theorem unturn (F : ℝ → Strip) (i : ℝ) : (F ∘ backwards) (backwards i) = F i := by
  simp only [Function.comp_apply,back_back]

theorem thin_turn {z : Z} (h : Thin f (Icc A C) z) :
    Thin (f ∘ backwards) (Icc (backwards C) (backwards A)) z := by
  intro i mi j mj ij vi vj
  obtain ⟨u,⟨ju,ui⟩,e⟩ := h _ (reverse_icc mj) _ (reverse_icc mi) (sub_lt_sub_left ij _) vj vi
  exact ⟨backwards u,⟨lt_sub_comm.mp ui,sub_lt_comm.mp ju⟩,by rwa [unturn]⟩

theorem ClearsSigned.turn (h : ClearsSigned J K.back (-p) m (f ∘ backwards)
    (Icc (backwards C) (backwards A)) U V F)
    (pu : MapsTo backwards P U) (qv : MapsTo backwards Q V) :
    ClearsSigned J K p m f (Icc A C) P Q F := by
  intro δ pos
  obtain ⟨M,g,e,k⟩ := h δ pos
  refine ⟨M,⟨g.appr,g.short,g.fixed,?_,?_,?_,?_⟩,?_,?_⟩
  · intro sub i mi mj
    simpa only [unturn] using g.lock sub _ (pu.closure back_cont mi) (qv.closure back_cont mj)
  · intro i mi
    simpa only [unturn] using g.horiz (backwards i)
      ⟨sub_le_sub_left mi.2 _,sub_le_sub_left mi.1 _⟩
  · intro i mi j mj l y
    have z := g.remains _ (pu mi) _ (qv mj)
    rw [unturn,unturn] at z
    exact z l y
  · intro l r sub tf v
    have inc : Icc (backwards r) (backwards l) ⊆ Icc (backwards C) (backwards A) := by
      intro j m
      simpa only [back_back] using back_order.antitone.mapsTo_Icc (sub (reverse_icc m))
    have t0 := thin_turn (g.thin _ _ inc (fun z => thin_turn (tf z)) v)
    simpa only [Function.comp_def,back_back] using t0
  · intro i mi j mj o n
    have a := e _ (pu mi) _ (qv mj) o.back
    rwa [back_ordinate,unturn,unturn,imp_iff_right n] at a
  intro eq i mi y
  have a := k eq (backwards i) ⟨sub_le_sub_left mi.2 _,sub_le_sub_left mi.1 _⟩
  rwa [back_ordinate,unturn,imp_iff_right y] at a

theorem FreeSigned.turn (h : FreeSigned J K p m f P Q F)
    (pu : MapsTo backwards U P) (qv : MapsTo backwards V Q) :
    FreeSigned J K.back (-p) m (f ∘ backwards) U V F := by
  intro i mi j mj o a
  have y := back_ordinate J K p (backwards i)
  rw [back_back] at y
  exact h _ (pu mi) _ (qv mj) (by simpa only [back_twice,neg_neg] using o.back) (y ▸ a)

theorem TerminalF.back_interval (h : TerminalF J K p m (Icc A C) a b) :
    TerminalB J K.back (-p) m (Icc (backwards C) (backwards A)) (backwards b) (backwards a) := by
  have e := back_icc (backwards C) (backwards A)
  rw [back_back,back_back] at e
  exact e ▸ h.back

theorem lower_turn (u : LowerBy (Chord.image J K p) f (Icc A C)) :
    LowerBy (Chord.image J K.back (-p)) (f ∘ backwards) (Icc (backwards C) (backwards A)) := by
  obtain ⟨l,g,w⟩ := u
  refine ⟨l,g,fun i mi => ?_⟩
  rw [Function.comp_apply,unturn_image]
  exact w _ (reverse_icc mi)

theorem TerminalF.open_cut (B : TerminalF J K p m (Icc A C) a b)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ A) (aa : A ≤ a) (bc : b ≤ C) (cr : C ≤ R)
    (u : LowerBy (Chord.image J K p) f (Icc A C))
    (cf : IsClosed F) (out : FreeSigned J K p m f (Ico A b) (Ioc b C) F) :
    ClearsSigned J K p m f (Icc A C) (Ico A b) (Ioc b C) F := by
  exact ClearsSigned.turn (B.back_interval.open_cut r.back v.back (back_order.antitone cr)
    (back_order.antitone bc) (back_order.antitone aa) (back_order.antitone la) (lower_turn u)
    cf (out.turn (fun _ => reverse_ioc) (fun _ => reverse_ico)))
    back_order.mapsTo_Ico back_order.mapsTo_Ioc

end
end Tame.Level

end
