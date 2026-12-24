module

public import Intrexagon.TubeGluing

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S U : Set Space} {a b u v t l r : ℝ}
  {I O L R P : Set Sphere} {M : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly Square
variable {F : R3 → Sphere} {f g : R3 → R3} {x y : R3}
open WeakSakuma.Radial
variable {s : ℝ} {z : Plane} {R : Domain → Sphere}

def rate (x : R3) : R3 := ((1-x.1)/4,x.2)
def back (x : R3) : R3 := ((3+x.1)/4,x.2)

structure Reads (K : Knot) (R : Domain → Sphere) (w : ℝ → R3) : Prop where
  cont : Continuous w
  shift : ∀ t (n : ℤ), w (t+n) = ((w t).1 + n,(w t).2)
  bound : ∀ t, ‖(w t).2‖ < 1
  reads : ∀ t, R (Turn.wrap (w t)) = onK K t

theorem reads_period {v : ℝ → R3} (c : ContinuousOn v (Icc a (a+1)))
    (e : v (a+1) = ((v a).1+1,(v a).2))
    (b : ∀ x ∈ Icc a (a+1), ‖(v x).2‖ < 1)
    (h : ∀ x ∈ Icc a (a+1), R (Turn.wrap (v x)) = onK K x) :
    ∃ w, Reads K R w := by
  let d (x : ℝ) : R3 := ((v x).1-x,(v x).2)
  have t : d a = d (a+1) := by unfold d; rw [e]; ext <;> dsimp <;> ring
  have p : ContinuousOn d (Icc a (a+1)) := (c.fst.sub continuousOn_id).prodMk c.snd
  let g := AddCircle.liftIco (1:ℝ) a d ∘ modOne
  have j : Continuous g := (AddCircle.liftIco_continuous t p).comp modOne_cont
  let w (x : ℝ) : R3 := ((g x).1+x,(g x).2)
  have l (x : ℝ) (m : x ∈ Ico a (a+1)) : w x = v x := by
    have y : g x = d x := AddCircle.liftIco_coe_apply m
    simp [w,y,d]
  have q (x : ℝ) (n : ℤ) : w (x+n) = ((w x).1+n,(w x).2) := by
    have y : g (x+n) = g x := by simp [g,modOne_add]
    simp [w,y,add_assoc]
  have z (x : ℝ) : ‖(w x).2‖ < 1 ∧ R (Turn.wrap (w x)) = onK K x := by
    obtain ⟨n,m,_⟩ := existsUnique_sub_zsmul_mem_Ico (by norm_num : (0:ℝ) < 1) x a
    have f : onK K (x-n • (1:ℝ)) = onK K x := (show Periodic (onK K) 1 from period K).sub_zsmul_eq n
    simp only [zsmul_eq_mul,mul_one] at m f
    have k := h _ (Ico_subset_Icc_self m)
    have u := b _ (Ico_subset_Icc_self m)
    rw [← l _ m,f] at k
    rw [← l _ m] at u
    have y : w x = ((w (x-n)).1+n,(w (x-n)).2) := by simpa using q (x-n) n
    rw [y]
    exact ⟨u,by simp only [Turn.wrap,Prod.map_apply,id_eq,modOne_add,modOne_integer,add_zero]; exact k⟩
  exact ⟨w,⟨(j.fst.add continuous_id).prodMk j.snd,q,fun x => (z x).1,fun x => (z x).2⟩⟩

theorem in_core {U : Set Sphere} {t : ℝ} (p : Fill H F U) (m : onK K t ∈ U) :
    invFunOn F box (onK K t) ∈ Banks.core := by
  obtain ⟨x,h,i⟩ := p.inside.onto m
  rw [← i,p.full.left (ball_subset_closedBall h)]
  exact h

theorem Trim.endpoints (q : Trim K H S I O L P a b d e M) (p : Solid H R L O d e s) :
    ∃ z ∈ Poly.inner, ∃ w ∈ Poly.inner,
      (R ∘ east) (1,z) = onK K a ∧ (R ∘ west) (1,z) = onK K a ∧
      (R ∘ east) (-1,w) = onK K b ∧ (R ∘ west) (-1,w) = onK K b := by
  obtain ⟨z,m,l⟩ := q.cut.start
  obtain ⟨y,n,r⟩ := q.cut.finish
  have j : mirror s y ∈ Poly.inner := inner_iff.mpr
    ((mirror_norm p.parts.sign _).trans_lt (inner_iff.mp n))
  have i := p.parts.start z (inner_slab m)
  have k := p.parts.finish _ (inner_slab j)
  rw [l,place_apply] at i
  rw [mirror_eq p.parts.sign,r,place_apply] at k
  exact ⟨z,m,_,j,i.1,i.2,k⟩

end
end Tame.Subdivision

end
