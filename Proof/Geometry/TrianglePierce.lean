module

public import TriangleFrame
public import TriangleWeights
public import MixedSlice
public import ResolveCrossing
public import ArcTriangleWeights

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Directions
open Set

theorem triangle_pierce {A U V W Z D : Space} {S G H : Space →ₗ[ℝ] ℝ} {m n r : ℝ}
    (gd : G (D-A)=0) (hd : H (D-A)=0) (hw : H (W-A)=0) (hz : H (Z-A)=0)
    (sw : 0 < S (W-A)) (wm : S (W-A) < m) (sz : 0 < S (Z-A)) (zm : S (Z-A) < m)
    (mu : m < S (U-A)) (un : S (U-A) < n) (mv : m < S (V-A)) (vn : S (V-A) < n)
    (nd : n < S (D-A)) (nw : G (W-A) < 0) (pz : 0 < G (Z-A))
    (opp : H (U-A)*H (V-A) < 0)
    (align : (G (U-A)-r)*H (V-A) = (G (V-A)-r)*H (U-A)) (hr : 0 < r)
    (small : r*S (D-A) < G (Z-A)*(S (D-A)-n))
    {f : ℝ → Space} {s : ℝ} (cf : Continuous f) (eq : f s = W)
    {J : Set ℝ} (approach : s ∈ closure {q | q ∈ J ∧ 0 < H (U-A)*H (f q-A)}) :
    ∃ q ∈ J, Minor.Certified ![A,U,V,f q,Z,D] := by
  obtain ⟨span, separate⟩ :=
    triangle_frame_of_signs sw sz nw pz hw hz (left_ne_zero_of_mul opp.ne)
  obtain ⟨β,hβ,gb⟩ := Triangle.fraction nw pz
  obtain ⟨q,hq,hq0⟩ := Triangle.zero_fraction opp
  have gq : (1-q)*G (U-A)+q*G (V-A) = r := by
    apply mul_right_cancel₀ (left_ne_zero_of_mul opp.ne)
    linear_combination (G (U-A)-r) * hq0 - q * align
  let y := (1-β)*S (W-A) + β*S (Z-A)
  let p := (1-q)*S (U-A) + q*S (V-A)
  have hy : y ∈ Ioo 0 m := convex_Ioo (𝕜 := ℝ) 0 m ⟨sw,wm⟩ ⟨sz,zm⟩
    (sub_nonneg.mpr hβ.2.le) hβ.1.le (sub_add_cancel _ _)
  have hp : p ∈ Ioo m n := convex_Ioo (𝕜 := ℝ) m n ⟨mu,un⟩ ⟨mv,vn⟩
    (sub_nonneg.mpr hq.2.le) hq.1.le (sub_add_cancel _ _)
  have zm' := zm.trans hp.1
  have pn := hp.2.trans nd
  have radial : r < G (Z-A) * (S (D-A) - p) / (S (D-A) - S (Z-A)) := by
    apply (lt_div_iff₀ (sub_pos.mpr (zm'.trans pn))).mpr
    exact ((mul_lt_mul_of_pos_left (sub_lt_self _ sz) hr).trans small).trans
      (mul_lt_mul_of_pos_left (sub_lt_sub_left hp.2 _) pz)
  let Y := (1-β) • W + β • Z
  have coord := fun L => Triangle.chord_coord L A
  have ys : S (Y-A) = y := coord S W Z β
  have yg : G (Y-A) = 0 := by unfold Y; rw [coord,add_comm,gb]
  have yh : H (Y-A) = 0 := by unfold Y; rw [coord,hw,hz,mul_zero,mul_zero,add_zero]
  have yd := hy.2.trans (mu.trans (un.trans nd))
  have pd := hy.1.trans yd
  have cr : (1-y/S (D-A)) • A + (y/S (D-A)) • D = Y := by
    suffices (1-y/S (D-A)) • A + (y/S (D-A)) • D - A = Y-A from sub_left_inj.mp this
    apply separate
    · rw [coord,sub_self,map_zero,mul_zero,zero_add,div_mul_cancel₀ _ pd.ne',ys]
    · rw [coord,sub_self,map_zero,mul_zero,gd,mul_zero,zero_add,yg]
    · rw [coord,sub_self,map_zero,mul_zero,hd,mul_zero,zero_add,yh]
  let P := (1-q) • U + q • V
  have ps : S (P-A) = p := coord S U V q
  obtain ⟨l,j,k,pl,pj,pk,sum,pi⟩ := Triangle.in_slice (Q := P) separate hz hd yh
    ((coord H U V q).trans hq0) gd yg (by rw [ps]; exact zm') (by rw [ys,ps]; exact hy.2.trans hp.1)
    (by rw [ps]; exact pn) (by rw [ps,show G (P-A) = r from (coord G U V q).trans gq]
                               exact mem_uIoo_of_lt hr radial)
  rw [add_comm _ k,← add_assoc] at sum
  rw [add_comm _ (k • Y),← add_assoc] at pi
  obtain ⟨v,d,core,nv,dd,zv,zd,ev,ed⟩ := Triangle.crossing_rows (div_pos hy.1 pd)
    ((div_lt_one pd).mpr yd) hβ.1 hβ.2 hq.1 pk pl pj sum cr pi
  apply resolve_crossing span _ H hd hz cf eq approach
  rw [Triangle.coeff_unique span nv ev,Triangle.coeff_unique span dd ed]
  exact Triangle.ready_of_height core (zv.symm ▸ div_pos (sub_pos.mpr hq.2) hq.1) zd

end Tame.Directions

end
