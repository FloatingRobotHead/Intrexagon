module

public import Intrexagon.AwayRanks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {A b C e p L t R i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {J : Camera}
  {K : Knot} {M : Strip ≃ₜ Strip}
variable {B : Set ℝ} {u : Z} {S : ℝ → ℝ → Prop}

theorem SameView.still (h : SameView J K p f D i) (v : Still f D M i) :
    SameView J K p (M ∘ f) D i := by
  filter_upwards [v,h] with x n m using (congrArg Prod.snd n).trans m

theorem HalfFrame.ejected (h : HalfFrame f A b C e P Q F)
    (g : Eject f (Icc A C) S F u B M) (n : M (f b) = f b) :
    HalfFrame (M ∘ f) A b C e P Q F := by
  refine ⟨h.cut,h.div,h.tk.mapped M,g.thin,h.closed,h.slab,fun z => h.avoid (locked_image g.fixed z).2,
    fun _ m z => h.locked _ m (locked_image g.fixed z).2,?_,?_⟩
  · intro i mi v
    obtain ⟨eq,z⟩ := locked_image g.fixed v
    simp only [Function.comp_apply,eq,n]
    exact h.room.1 _ mi z
  intro i mi v
  obtain ⟨eq,z⟩ := locked_image g.fixed v
  simp only [Function.comp_apply,eq,n]
  exact h.room.2 _ mi z

theorem Traced.ejected (h : Traced J K p f D P Q)
    (k : Pieces f D P Q) (g : Eject f D (adverse f P Q) F u B M) :
    Traced J K p (M ∘ f) D P Q := by
  intro i mi j mj l z
  have v : (f j).1 < (f i).1 := by simpa only [Function.comp_apply,g.height] using l
  obtain ⟨y,x⟩ := g.keeps _ (k.last mj) _ (k.first mi) ⟨mj,mi,v⟩ z.symm
  simp only [Function.comp_apply,y.at_point (k.last mj),x.at_point (k.first mi)] at z
  have s := h _ mi _ mj v z
  exact ⟨s.aligned,s.off,s.weak,s.high.still x,s.low.still y⟩

theorem CutFiber.ejected (h : CutFiber J K p f D P Q b)
    (nz : ordinate J K p b ≠ 0) (g : Eject f D S F (f b).2 B M) (n : M (f b) = f b) :
    CutFiber J K p (M ∘ f) D P Q b := by
  refine ⟨fun z => (nz z).elim,?_⟩
  intro _ i mi a
  simp only [Function.comp_apply,n] at a
  obtain ⟨x,y⟩ := h.2 nz i mi (g.visits (show i ∈ visits (M ∘ f) D (f b).2 from ⟨mi,a⟩)).2
  refine ⟨x.still (g.removes _ mi a).2,?_⟩
  intro j mj z l
  simp only [Function.comp_apply,n,g.height] at z l
  exact y _ mj (g.visits (show j ∈ visits (M ∘ f) D (f b).2 from ⟨mj,z⟩)).2 l

theorem OrdinaryData.ejected (h : OrdinaryData J K p L t R A b C f P Q F)
    (nz : ordinate J K p b ≠ 0)
    (g : Eject f (Icc A C) (adverse f P Q) F (f b).2 B M) (n : M (f b) = f b) :
    OrdinaryData J K p L t R A b C (M ∘ f) P Q F := by
  have v := h.frame.ejected g n
  have tr := h.traces.ejected h.frame.tk g
  have mt : t ∈ Icc A C := by
    rcases h.endpoints with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact right_mem_Icc.mpr h.target.lt.le
    exact left_mem_Icc.mpr h.target.tr.le
  have pin : (M ∘ f) t ∈ F ∨ t ∈ Q :=
    h.pin.imp_left fun y => (show (M ∘ f) t = f t from g.fixed y).symm ▸ y
  have diff : ((M ∘ f) b).2.2 ≠ 0 → ((M ∘ f) t).2 ≠ ((M ∘ f) b).2 := by
    rw [show (M ∘ f) b = f b from n]
    exact fun z e => h.apart z (g.visits ⟨mt,e⟩).2
  refine ⟨h.target,h.survey,h.dust,h.endpoints,h.source,v,pin,?_,diff,tr,tr.errors v.tk h.dust.sparse,h.fiber.ejected nz g n⟩
  rintro pin' ⟨i,⟨mi,j,mj,l,e⟩,hit⟩
  obtain ⟨zt,pt⟩ := locked_image g.fixed pin'
  have z : (M ∘ f) t = f t := zt
  have k := h.frame.tk
  have a : (f j).1 < (f i).1 := by simpa only [Function.comp_apply,g.height] using l
  obtain ⟨y,x⟩ := g.keeps _ (k.last mj) _ (k.first mi) ⟨mj,mi,a⟩ e.symm
  rw [z] at hit
  simp only [Function.comp_apply,y.at_point (k.last mj),x.at_point (k.first mi)] at e hit
  exact h.center pt ⟨i,⟨mi,j,mj,a,e⟩,hit⟩

end
end Tame.Level

end
