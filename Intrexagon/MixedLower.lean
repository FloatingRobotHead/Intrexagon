module

public import Intrexagon.MixedRestore

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w s L R : ℝ} {D : Set ℝ}
  {C : Set Pt}
open Graph Level
open Turn Stack Flow
variable {M : Strip ≃ₜ Strip} {f : ℝ → Strip}

theorem lower_motion (h : OrdArc J K p L t R) (dust : CleanPlane J K p)
    (m : b ∈ Ioo L t) (g : Forward J K p L b t ∨ OrdinaryCut J K p L b t)
    (op : OpenHalves f L t R) (low : LowerBy (Chord.image J K p) f (Icc L t)) :
    LowerMotion f L b t := by
  have post := h.plain h.track.left Subset.rfl low
  obtain ⟨c,⟨bc,ct⟩,ne,ε,pos,gap⟩ := trim_end h m op post.cont
  apply LowerMotion.restore _ pos gap
  have u : Icc L c ⊆ Icc L t := Icc_subset_Icc_right ct.le
  have sub : Icc L c ⊆ Icc L R := u.trans h.track.left
  have cut : b ∈ Ioo L c := ⟨m.1,bc⟩
  have v : OrdArc J K p L c R := ⟨⟨m.1.trans bc,ct.trans h.tr,h.rp,h.pl,h.live⟩,h.core,h.off,h.bounds⟩
  have avoid (i) (mi : i ∈ Icc L c) : f i ∉ abovePlane := (op.below i ⟨mi.1,mi.2.trans_lt ct⟩).not_ge
  have src : CutSource J K p .plane L b c (Ico L b) (Ioc b c) := by
    rcases g with ⟨a,y,q⟩|z
    · exact .forward y ⟨q.pair,fun _ x _ y => q.stop _ (u x) _ (u y)⟩
    exact .ordinary rfl ⟨z.ab,bc,z.away,z.skips,
      fun _ mi _ mj => z.miss _ mi _ (Icc_subset_Icc_right ct.le mj)⟩
  have mc := right_mem_Icc.mpr (m.1.trans bc).le
  have diff : (f c).2 ≠ (f b).2 := fun e =>
    ne ((low.fixed (u mc)).symm.trans (e.trans (low.fixed (Ioo_subset_Icc_self m))))
  obtain ⟨fr,o⟩ := (h.plain sub u low).opens v dust (.inl ⟨rfl,rfl⟩) cut src diff
    above_closed above_safe (.inr ⟨bc,le_rfl⟩) (fun _ x y => (avoid _ x y).elim)
    (fun y => (avoid _ mc y).elim)
  simpa only [insert_right_Ico cut.1.le,insert_left_Ioc cut.2.le] using fr.finish_ordered Tip.repaired o

theorem MixedArc.lower (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (g : OftenForward J K p L t ∨ OftenFree J K p L t) : LeftRule J K p L t R := by
  have q : ∃ᶠ b in 𝓝[<] t, Forward J K p L b t ∨ OrdinaryCut J K p L b t :=
    g.elim (fun v => v.mono fun _ e => Or.inl e) (fun v => v.mono fun _ e => Or.inr e.2)
  intro f op low δ pos
  obtain ⟨b,m,y⟩ := frequently_iff.mp q (Ioo_mem_nhdsLT (max_lt h.lt (sub_lt_self _ pos)))
  obtain ⟨M,a,k,z,o⟩ := lower_motion h.toOrdArc s.dust ⟨(max_lt_iff.mp m.1).1,m.2⟩ y op low δ pos
  exact ⟨b,m,M,a,k,fun _ i => z i,Or.inl o⟩

end
end Tame.Angle

end
