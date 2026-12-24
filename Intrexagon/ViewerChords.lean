module

public import Intrexagon.ResidualTests

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Metric TopologicalSpace Ray
noncomputable section

variable {Y : Type} [MetricSpace Y] [SecondCountableTopology Y]
  {P : Y → Space} {p : Y} {h : Space}

def EscapesLines (P : Y → Space) :=
  ∀ W : Set Y, IsOpen W → W.Nonempty → ∀ a v : Space, ∃ q ∈ W, P q ∉ axisLine a v

def chord (P : Y → Space) (p : Y) (w : Y × ℝ × Space) :=
  0 < w.2.1 ∧ P w.1 - P p = w.2.1 • w.2.2

def Secant (P : Y → Space) (p : Y) (h : Space) :=
  ∃ (q : ℕ → Y) (δ : ℕ → ℝ) (v : ℕ → Space), Tendsto q atTop (𝓝 p) ∧
    Tendsto δ atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 h) ∧
    ∀ n, 0 < δ n ∧ P (q n) - P p = δ n • v n

def TwoSecants (P : Y → Space) (p : Y) :=
  ∃ h : Space, h ≠ 0 ∧ Secant P p h ∧ Secant P p (-h)

omit [SecondCountableTopology Y] in
theorem chord_open (c : Continuous P) (W : Set (Y × ℝ × Space)) (o : IsOpen W) :
    IsOpen {p | ∃ w ∈ W, chord P p w} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨⟨q,d,v⟩,m,pd,e⟩
  change 0 < d at pd
  change P q - P p = d • v at e
  let H (r : Y) := d⁻¹ • (P q - P r)
  have ch : Continuous H := by unfold H; fun_prop
  have hit : (q,d,H p) ∈ W := by simpa only [H,e,inv_smul_smul₀ pd.ne'] using m
  have ct : Continuous (fun r => (q,d,H r)) := continuous_const.prodMk (continuous_const.prodMk ch)
  filter_upwards [(ct.tendsto p).eventually (o.mem_nhds hit)] with r hr
  exact ⟨_,hr,pd,(smul_inv_smul₀ pd.ne' _).symm⟩

omit [SecondCountableTopology Y] in
theorem EscapesLines.secant (l : EscapesLines P) (c : Continuous P) (p : Y) :
    ∃ h : Space, h ≠ 0 ∧ Secant P p h := by
  have fr : ∃ᶠ q in 𝓝 p, P q ≠ P p := by
    apply frequently_iff.mpr
    intro U m
    obtain ⟨W,s,o,e⟩ := _root_.mem_nhds_iff.mp m
    obtain ⟨q,mq,no⟩ := l W o ⟨p,e⟩ (P p) 0
    exact ⟨q,s mq,fun a => no (by simp [a,axisLine])⟩
  obtain ⟨q,hq,neq⟩ := exists_seq_forall_of_frequently fr
  let v (n : ℕ) := P (q n) - P p
  let H (n : ℕ) := ‖v n‖⁻¹ • v n
  have pos (n) := norm_pos_iff.mpr (show v n ≠ 0 from sub_ne_zero.mpr (neq n))
  have on (n) : H n ∈ sphere (0:Space) 1 := by
    rw [mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.mpr (neq n))
  obtain ⟨h,m,j,s,lim⟩ := (isCompact_sphere (0:Space) 1).tendsto_subseq on
  have nz : h ≠ 0 := by intro z; simp [z] at m
  have size : Tendsto (fun n => ‖v n‖) atTop (𝓝 0) := by
    simpa only [v,Function.comp_apply,sub_self,norm_zero] using
      (((c.tendsto p).comp hq).sub_const (P p)).norm
  exact ⟨h,nz,q ∘ j,_,_,hq.comp s.tendsto_atTop,size.comp s.tendsto_atTop,lim,
    fun n => ⟨pos (j n),(smul_inv_smul₀ (pos (j n)).ne' _).symm⟩⟩

omit [SecondCountableTopology Y] in
theorem Secant.reverse (w : Secant P p h) (a : Generic.Approximates (chord P) p) :
    Secant P p (-h) := by
  obtain ⟨q,d,v,cq,cd,cv,e⟩ := w
  have lim : Tendsto (fun n => (p,d n,-v n)) atTop (𝓝 (p,0,-h)) :=
    tendsto_const_nhds.prodMk_nhds (cd.prodMk_nhds cv.neg)
  have rev : ∀ᶠ n in atTop, chord P (q n) (p,d n,-v n) := by
    apply Eventually.of_forall
    intro n
    exact ⟨(e n).1,by change P p - P (q n) = d n • -v n; rw [smul_neg,← (e n).2,neg_sub]⟩
  obtain ⟨r,cr,z⟩ := exists_seq_forall_of_frequently (a.sequence cq lim rev)
  exact ⟨_,_,_,cr.fst_nhds,cr.snd_nhds.fst_nhds,cr.snd_nhds.snd_nhds,z⟩

theorem two_secants (l : EscapesLines P) (c : Continuous P) :
    ∀ᶠ p in residual Y, TwoSecants P p := by
  filter_upwards [Generic.approximate (R := chord P) (chord_open c)] with p a
  obtain ⟨h,n,w⟩ := l.secant c p
  exact ⟨h,n,w,w.reverse a⟩

theorem escapes_viewers {K : Knot} {I C : Set ℝ} (h : View.ViewSet K I C) :
    EscapesLines (fun p : C => K.curve p) := by
  rintro W o ⟨p,m⟩ a v
  obtain ⟨U,ou,rfl⟩ := isOpen_induced_iff.mp o
  obtain ⟨q,⟨uq,cq⟩,n⟩ := h.off U ou ⟨p.val,m,p.property⟩ a v
  exact ⟨⟨q,cq⟩,uq,n⟩

end
end Tame.Graph

end
