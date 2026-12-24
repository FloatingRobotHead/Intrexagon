module

public import SliceFrame
public import ArcTriangleWeights
public import TriangleWeights
public import MixedSlice
public import Mathlib.Tactic.Module

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Set
noncomputable section

def cutForm (L X : Space →ₗ[ℝ] ℝ) (y z t r : ℝ) : Space →ₗ[ℝ] ℝ :=
  (t-y) • X - (r*t-z) • L

theorem cutForm_apply (L X : Space →ₗ[ℝ] ℝ) (y z t r : ℝ) (V : Space) :
    cutForm L X y z t r V = (t-y)*X V - (r*t-z)*L V := rfl

theorem slice_geometry {E Q F G P M Y : Space} {H L X : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (off : H M ≠ d) (he : H E = d) (hq : H Q = d) (hf : H F = d)
    (hg : H G = d) (hp : H P = d) {u y v t q r z : ℝ}
    (hu : u ∈ Ioo (0:ℝ) 1) (edge : Y = u • E + (1-u) • P)
    (ly : L (Y-P) = y) (xy : X (Y-P) = z) (lv : L (Q-P) = v)
    (xv : X (Q-P) = q*v) (lg : L (G-P) = t) (xg : X (G-P) = r*t)
    (cut : cutForm L X y z t r (F-P) = t*(z-r*y))
    (lf : L (F-P) < y) (hy : y < v) (hv : 0 < v) (ht : v < t)
    (slice : (q-r)*v ∈ uIoo 0 ((z-r*y)*(t-v)/(t-y))) :
    Nonempty (Marker E Q F G P) ∧ Submodule.span ℝ {M-E,F-E,G-E} = ⊤ := by
  let D := cutForm L X y z t r
  have dy : D (Y-P) = t*(z-r*y) := by rw [cutForm_apply,xy,ly]; ring
  have dg : D (G-P) = t*(z-r*y) := by rw [cutForm_apply,xg,lg]; ring
  have neq : z-r*y ≠ 0 := by
    intro eq
    simp [eq] at slice
  have diff : D G ≠ D P :=
    sub_ne_zero.mp (by rw [← map_sub,dg]; exact mul_ne_zero (hv.trans ht).ne' neq)
  have on_line {Z} (hz : D (Z-P) = t*(z-r*y)) : D Z = D G := by
    simpa only [map_sub,sub_left_inj] using hz.trans dg.symm
  have cy := on_line dy
  have center := on_line cut
  have de : D E ≠ D G := by
    intro same
    have e := cy
    rw [edge,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,same] at e
    apply diff
    apply mul_left_cancel₀ (sub_pos.mpr hu.2).ne'
    linear_combination -e
  have hfg : L F ≠ L G := by
    intro eq
    have le := lf.trans (hy.trans ht)
    rw [← lg,map_sub,map_sub,eq] at le
    exact lt_irrefl _ le
  obtain ⟨span,inj⟩ := slice_frame off he hf hg center de hfg
  obtain ⟨b,hb,st⟩ := fraction lf (hy.trans ht)
  have on (B : Space →ₗ[ℝ] ℝ) (U V : Space) (s u h : ℝ)
      (su : s+u=1) (a : B U = h) (b : B V = h) : B (s • U + u • V) = h := by
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,a,b,← add_mul,su,one_mul]
  have hyH : H Y = d := edge.symm ▸ on H E P _ _ _ (add_sub_cancel ..) he hp
  have mix : Y = (1-b) • F + b • G := by
    apply inj
    · exact hyH.trans (on H F G _ _ _ (sub_add_cancel ..) hf hg).symm
    · apply (sub_left_inj (a := L P)).mp
      rw [← map_sub,← map_sub,ly,chord_coord,lg,add_comm]
      exact st.symm
    · exact cy.trans (on D F G _ _ _ (sub_add_cancel ..) center rfl).symm
  let R := X - r • L
  have sep (a b : Space) (l : L a = L b) (x : R a = R b) (h : H a = H b) : a = b := by
    simp only [R,LinearMap.sub_apply,LinearMap.smul_apply,l,sub_left_inj] at x
    exact inj a b h l (by rw [cutForm_apply,cutForm_apply,l,x])
  have gy : R (G-P) = 0 := by simp [R,xg,lg]
  obtain ⟨i,j,k,hi,hj,hk,total,inside⟩ := in_slice (X := Y) (Y := G) (Z := P) (Q := Q)
    sep (by simp [hyH,hp]) (by simp [hg,hp]) (by simp) (by simp [hq,hp]) gy
    (by simp) (by rwa [ly,lv]) (by simpa [lv] using hv) (by rwa [lv,lg]) (by
      simp only [R,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,xv,lv,ly,lg,xy,← sub_mul]
      exact slice)
  have cross : (1-(1-u)) • E + (1-u) • P = (1-b) • F + b • G := by
    rw [sub_sub_cancel,←edge,mix]
  have pierce : (1-(1:ℝ)) • E + (1:ℝ) • Q = i • ((1-b) • F + b • G) + j • G + k • P := by
    rw [sub_self,zero_smul,zero_add,one_smul,←mix,inside]
  obtain ⟨v,d,core,nv,nd,zv,zd,ev,ed⟩ := crossing_rows (sub_pos.mpr hu.2)
    (sub_lt_self _ hu.1) hb.1 hb.2 zero_lt_one hi hj hk total cross pierce
  exact ⟨⟨⟨v,d,core,nv,nd,by simpa using zv,zd,ev,ed⟩⟩,span⟩

end
end Tame.Triangle

end
