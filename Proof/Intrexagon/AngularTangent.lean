module

public import Intrexagon.AngularMatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i k x y z u v w r s : ℝ} {V W : Set ℝ} {A T : Pt}
variable {g : ℝ → ℝ} {τ σ m : ℝ}

def InBoxes (J : Camera) (K : Knot) (p : ℝ) (σ m : ℝ) (S T : Set ℝ) :=
  ∀ x ∈ S, ∀ y ∈ T, front J K p x ∧ front J K p y ∧
    σ * ((proj J K p x).2 - (proj J K p y).2) ≤ m * |(proj J K p x).1 - (proj J K p y).1|

theorem InBoxes.scale (h : InBoxes J K p σ m V W)
    (q : depth J K t p < 0) (e : proj J K t p = (x,g x))
    (u : s ∈ V) (v : i ∈ W) (ns : depth J K t s ≠ 0) (ni : depth J K t i ≠ 0)
    (f : factor J K t p s = τ * |factor J K t p s|) (a : proj J K t s = A)
    (b : proj J K t i = (x+|factor J K t p s| *z, g (x+|factor J K t p s| *z))) :
    σ*(τ*(A.2-g x) - factor J K t p i*z*dslope g x (x+|factor J K t p s| *z)) ≤
      m*|τ*(A.1-x)-factor J K t p i*z| := by
  obtain ⟨fs,fi,k⟩ := h s u i v
  apply rescale z (show factor J K t p s ≠ 0 from mul_ne_zero ns fs.pos.ne') f
  simpa only [read q.ne ns fs,read q.ne ni fi,e,a,b,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul,
    add_sub_add_left_eq_sub] using k

theorem Refined.bound (h : Refined J K t g x)
    (q : depth J K t p < 0) (e : proj J K t p = (x,g x))
    (n : depth J K t i ≠ 0) (f : proj J K t i = (x,g x))
    (u : V ∈ 𝓝 t) (v : W ∈ 𝓝 i) (c : InBoxes J K p σ m V W)
    (a : Approaching J K t A τ) (d : ℝ) :
    σ*(τ*(A.2-g x) - factor J K t p i*d*deriv g x) ≤ m*|τ*(A.1-x)-factor J K t p i*d| := by
  have ft := faces.mpr q
  have fi := (c _ (mem_of_mem_nhds u) _ (mem_of_mem_nhds v)).2.1
  have s := continuous_fst.tendsto (t,i,d)
  have y := continuous_snd.tendsto (t,i,d)
  have k := y.fst_nhds
  have z := y.snd_nhds
  have l : Tendsto (fun w : ℝ × ℝ × ℝ => |factor J K t p w.1|) (𝓝 (t,i,d)) (𝓝 0) := by
    simpa only [factor,depth_self,zero_mul,abs_zero] using
      (factor_cont tendsto_const_nhds s ft t).abs
  have o := (factor_cont tendsto_const_nhds k fi t).mul z
  have b : Tendsto (fun w : ℝ × ℝ × ℝ => x + |factor J K t p w.1| * w.2.2)
      (𝓝 (t,i,d)) (𝓝 x) := by simpa only [zero_mul,add_zero] using (l.mul z).const_add x
  have r := ((continuousAt_dslope_same.mpr h.diff).tendsto.comp b)
  rw [dslope_same] at r
  refine le_of_tendsto_of_tendsto_of_frequently
    (((o.mul r).const_sub (τ*(A.2-g x))).const_mul σ)
    ((o.const_sub (τ*(A.1-x))).abs.const_mul m) ?_
  have g := (s.eventually (eventually_mem_set.mpr u)).and
    ((k.eventually (eventually_mem_set.mpr v)).and
      (k.eventually ((depth_ct J K t).continuousAt.eventually_ne n)))
  exact ((h.matching n f q a d).and_eventually g).mono fun w z =>
    c.scale q e z.2.1 z.2.2.1 z.1.1 z.2.2.2 z.1.2.1 z.1.2.2.1 z.1.2.2.2

theorem Refined.tangent (h : Refined J K t g x)
    (q : depth J K t p < 0) (e : proj J K t p = (x,g x))
    (n : depth J K t i ≠ 0) (f : proj J K t i = (x,g x))
    (u : V ∈ 𝓝 t) (v : W ∈ 𝓝 i) (c : InBoxes J K p σ m V W)
    (a : Approaching J K t A τ) :
    σ*τ*(A.2-g x - deriv g x*(A.1-x)) ≤ 0 := by
  have fi := (c _ (mem_of_mem_nhds u) _ (mem_of_mem_nhds v)).2.1
  have l : factor J K t p i ≠ 0 := mul_ne_zero n fi.pos.ne'
  have b := h.bound q e n f u v c a (τ*(A.1-x)/factor J K t p i)
  rw [mul_div_cancel₀ _ l,sub_self,abs_zero,mul_zero] at b
  linarith only [b]

end
end Tame.Angle

end
