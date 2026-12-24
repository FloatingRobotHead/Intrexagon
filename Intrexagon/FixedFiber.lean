module

public import Intrexagon.ResidualContact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {A b C e p δ i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {J : Camera}
  {K : Knot} {M : Strip ≃ₜ Strip}

theorem SplitAt.joint (s : SplitAt A b C P Q) (hb : b ∈ Ioo A C) :
    b ∈ closure P ∩ closure Q := by
  have l : b ∈ closure (Ico A b) := by rw [closure_Ico hb.1.ne]; exact ⟨hb.1.le,le_rfl⟩
  have r : b ∈ closure (Ioc b C) := by rw [closure_Ioc hb.2.ne]; exact ⟨le_rfl,hb.2.le⟩
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨l,r⟩
  exact ⟨r,l⟩

theorem HalfFrame.fix_cut (h : HalfFrame f A b C e P Q F)
    (g : Cleared M f (Icc A C) P Q {y | Signed .plane y} F δ) : M (f b) = f b :=
  g.lock (fun _ m => signed_plane m) b (h.div.joint h.cut).1 (h.div.joint h.cut).2

theorem HalfRead.agree (h : HalfRead J K p f D) (inj : InjOn f D) (mi : i ∈ D) (mj : j ∈ D)
    (eq : (f i).2 = (f j).2) (ne : (f i).2.2 ≠ 0) :
    ordinate J K p i = ordinate J K p j := by
  rcases lt_trichotomy (f j).1 (f i).1 with lt|e|lt
  · exact (h.see _ mi _ mj lt eq ne).1.on.symm
  · rw [inj mj mi (Prod.ext e eq.symm)]
  exact (h.see _ mj _ mi lt eq.symm ((congrArg Prod.snd eq.symm).trans_ne ne)).1.on

theorem HalfRead.uniform (h : HalfRead J K p f D) (tk : Pieces f D P Q)
    (c : ContinuousOn (ordinate J K p) D) (mb : b ∈ D) (y : ordinate J K p b ≠ 0) :
    ∃ η > 0, ∀ i ∈ D, dist (f i).2 (f b).2 < η → η < |ordinate J K p i| := by
  let d := |ordinate J K p b| / 2
  have pos := abs_pos.mpr y
  have k : IsCompact {i ∈ D | |ordinate J K p i| ≤ d} :=
    tk.comp.of_isClosed_subset (tk.comp.isClosed.isClosed_le c.abs continuousOn_const)
      (fun _ a => a.1)
  have u := k.image_of_continuousOn (tk.cont.snd.mono (fun _ a => a.1))
  have n : (f b).2 ∈ ((fun i => (f i).2) '' {i ∈ D | |ordinate J K p i| ≤ d})ᶜ := by
    rintro ⟨i,⟨mi,hx⟩,e⟩
    have nz := (congrArg Prod.snd ((h.real b mb y).here mb)).trans_ne y
    have q := h.agree tk.inj mb mi e.symm nz
    rw [← q] at hx
    exact (half_lt_self pos).not_ge hx
  obtain ⟨ρ,pρ,r⟩ := Metric.mem_nhds_iff.mp (u.isClosed.isOpen_compl.mem_nhds n)
  refine ⟨min d ρ,lt_min (half_pos pos) pρ,?_⟩
  intro i mi l
  exact lt_of_le_of_lt (min_le_left d ρ) (lt_of_not_ge fun e =>
    r (show (f i).2 ∈ ball (f b).2 ρ from (lt_min_iff.mp l).2) ⟨i,⟨mi,e⟩,rfl⟩)

def CutFiber (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip) (D P Q : Set ℝ) (b : ℝ) :=
  (ordinate J K p b = 0 → (f b).2 ∉ ErrorFootprint f P Q) ∧
  (ordinate J K p b ≠ 0 → ∀ i ∈ D, (f i).2 = (f b).2 →
    SameView J K p f D i ∧ ∀ j ∈ D, (f j).2 = (f b).2 → (f j).1 < (f i).1 →
      Bond J K p j i)

theorem HalfRead.cut_fiber (h : HalfRead J K p f (Icc A C))
    (fr : HalfFrame f A b C e P Q F) (c : ContinuousOn (ordinate J K p) (Icc A C)) :
    ∃ η > 0, ∀ δ < η, ∀ M, Cleared M f (Icc A C) P Q {y | Signed .plane y} F δ →
      StillAway J K p .plane f (Icc A C) δ M →
      CutFiber J K p (M ∘ f) (Icc A C) P Q b := by
  have mb := Ioo_subset_Icc_self fr.cut
  by_cases z : ordinate J K p b = 0
  · refine ⟨1,one_pos,fun δ _ M g _ => ⟨?_,fun ne => (ne z).elim⟩⟩
    rintro _ ⟨i,⟨mi,j,mj,lt,eq⟩,e⟩
    obtain ⟨ei,ej,y⟩ := g.remains _ mi _ mj lt eq
    simp only [Function.comp_apply,ei,ej,fr.fix_cut g] at e lt eq
    have ii := fr.tk.first mi
    have ne : (f i).2.2 ≠ 0 := fun q => y (Or.inl q)
    exact (h.see _ ii _ (fr.tk.last mj) lt eq ne).2 ((h.agree fr.tk.inj ii mb e ne).trans z)
  obtain ⟨η,pos,a⟩ := h.uniform fr.tk c mb z
  refine ⟨η,pos,fun δ d M g k => ⟨fun y => (z y).elim,?_⟩⟩
  have fixed (i) (mi : i ∈ Icc A C) (eq : ((M ∘ f) i).2 = ((M ∘ f) b).2) :
      SameView J K p (M ∘ f) (Icc A C) i ∧ M (f i) = f i := by
    simp only [Function.comp_apply,fr.fix_cut g] at eq
    have dist : dist (f i).2 (f b).2 < η := by
      have s := g.short (f i)
      rw [Prod.dist_eq,max_lt_iff,eq] at s
      exact (dist_comm _ _).trans_lt (s.2.trans d)
    have y := a i mi dist
    have u := k rfl i mi (d.trans y)
    exact ⟨(h.real _ mi (abs_pos.mp (pos.trans y))).map (fr.tk.cont _ mi) u,u.eq_of_nhds⟩
  intro _ i mi eq
  obtain ⟨a1,b1⟩ := fixed i mi eq
  refine ⟨a1,?_⟩
  intro j mj ej lt
  have b2 := (fixed j mj ej).2
  simp only [Function.comp_apply,b1,b2,fr.fix_cut g] at eq ej lt
  have y := ((congrArg Prod.snd (eq.trans ((h.real b mb z).here mb)))).trans_ne z
  exact (h.see _ mi _ mj lt (eq.trans ej.symm) y).1

end
end Tame.Level

end
