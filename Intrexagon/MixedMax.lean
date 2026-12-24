module

public import Intrexagon.MixedSelect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w L R : ℝ}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {f : ℝ → Strip}

def Backward (J : Camera) (K : Knot) (p L b t : ℝ) :=
  ∃ d ∈ Ioo b t, TerminalB J K p .plane (Ico L t) b d

def OftenBackward (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∃ᶠ i in 𝓝[<] t, Backward J K p L i t

def OftenFree (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∃ᶠ i in 𝓝[<] t, proj J K p i ≠ proj J K p t ∧ OrdinaryCut J K p L i t

theorem MixedArc.options (h : MixedArc J K p L t R)
    (n : ¬ OftenForward J K p L t) (w : ¬ OftenBackward J K p L t) :
    OftenFree J K p L t := by
  intro missed
  obtain ⟨x,xt,near⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhdsLT h.lt) (inter_mem (not_frequently.mp n)
      (inter_mem (not_frequently.mp w) missed)))
  obtain ⟨v,⟨xv,vt⟩,away⟩ := h.late xt
  have lv := (near ⟨xv,vt⟩).1.1
  obtain ⟨l,⟨vl,lt⟩,ne,skip⟩ := h.skip lv.le vt h.tr.le (proj J K p t)
  have ll := lv.trans vl
  apply (near ⟨xv.trans vl,lt⟩).2.2.2
  refine ⟨ne,ll,lt,h.off _ ⟨ll.le,lt.le.trans h.tr.le⟩,skip,?_⟩
  intro i mi j mj g
  have ij := g.bond.apart (mi.2.trans mj.1)
  have jt := h.before mi.1 ij mj.2 g
  obtain ⟨a,ma,b,mb,ai,jb,c⟩ := h.expand (Ico_subset_Icc_self.trans h.track.left)
    ⟨mi.1,ij.trans jt⟩ ⟨mi.1.trans ij.le,jt⟩ ij (.inl g)
  have ab := ai.trans_lt (ij.trans_le jb)
  rcases c with c|c
  · have xa := lt_of_not_ge (fun e => away b ⟨vl.le.trans (mj.1.trans jb),mb.2.le⟩
      a ⟨ma.1,e⟩ c.active)
    exact (near ⟨xa,ab.trans mb.2⟩).2.2.1 ⟨b,⟨ab,mb.2⟩,c⟩
  apply (near ⟨xv.trans (vl.trans_le (mj.1.trans jb)),mb.2⟩).2.1
  refine ⟨a,⟨ma.1,ab⟩,c.pair,?_⟩
  intro u mu v mv e
  have vt := h.before mu.1 e.lt mv.2 e.active
  exact c.stop u ⟨mu.1,e.lt.trans vt⟩ v ⟨mv.1,vt⟩ e

end
end Tame.Angle

end
