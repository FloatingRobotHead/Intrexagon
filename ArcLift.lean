module

public import ArcAxes
public import ArcOff
public import ArcSpan
public import ArcWeights
public import ArcTriangleWeights
public import MixedSlice
public import MoveTip
public import ResolveCrossing

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Arc
open Set
noncomputable section

private theorem intersections {U T S Z W V n : Space} {H F X : Space →ₗ[ℝ] ℝ}
    (sep : ∀ a b : Space, F a = F b → X a = X b → H a = H b → a = b)
    {d : ℝ} (hu : H U = d) (ht : H T = d) (hs : H S = d)
    (hz : H Z = d) (hw : H W = d) (hv : H V = d)
    (hn : H n = 1) (fn : F n = 0) (xn : X n = 0)
    (fv : F (V-U) = 1) (xv : X (V-U) = 0)
    {β y q r l j a b : ℝ}
    (cy : (1-β)*F (Z-U) + β*F (W-U) = y)
    (cx : (1-β)*X (Z-U) + β*X (W-U) = 0)
    (sum : r+l+j=1) (height : (1-y)*a+y*b=β) (zero : r*β+l+j*b=0)
    (pf : (1-q)*F (T-U)+q*F (S-U)=r*y+l*F (W-U)+j)
    (px : (1-q)*X (T-U)+q*X (S-U)=l*X (W-U)) :
    (1-y) • (U+a • n) + y • (V+b • n) = (1-β) • Z + β • (W+n) ∧
    (1-q) • T + q • S = r • ((1-β) • Z + β • (W+n)) + l • (W+n) + j • (V+b • n) := by

  let A := U + a • n
  let B := V + b • n
  let C := W + n
  let Q := (1-β) • Z + β • C
  have pair (L : Space →ₗ[ℝ] ℝ) (k : ℝ)
      (l₁ : (1-y)*L (A-U) + y*L (B-U) = k)
      (l₂ : (1-β)*L (Z-U) + β*L (C-U) = k)
      (l₃ : (1-q)*L (T-U) + q*L (S-U) =
        r*k + l*L (C-U) + j*L (B-U)) :
      L ((1-y) • A + y • B) = L Q ∧
      L ((1-q) • T + q • S) = L (r • Q + l • C + j • B) := by
    have e : L (Q-U) = k := (Triangle.chord_coord L U Z C β).trans l₂
    constructor <;> apply (sub_left_inj (a := L U)).mp <;> rw [← map_sub,← map_sub]
    · exact ((Triangle.chord_coord L U A B y).trans l₁).trans e.symm
    rw [Triangle.chord_coord,Triangle.triangle_coord _ _ _ _ _ sum,e,l₃]
  simp only [map_sub] at fv xv cy cx pf px
  have ff := pair F y (by simp [A,B,fn,fv]) (by simpa [C,fn] using cy) (by simpa [C,B,fn,fv] using pf)
  have xx := pair X 0 (by simp [A,B,xn,xv]) (by simpa [C,xn] using cx) (by simpa [C,B,xn,xv] using px)
  have hh := pair H β (by simpa [A,B,hu,hv,hn] using height) (by simp [C,hz,hw,hu,hn])
    (by simpa [B,C,ht,hs,hv,hw,hu,hn] using zero.symm)
  exact ⟨sep _ _ ff.1 xx.1 hh.1,sep _ _ ff.2 xx.2 hh.2⟩

theorem lifted {U T S W V n : Space} {H F X : Space →ₗ[ℝ] ℝ}
    {f : ℝ → Space} {z : ℝ} {J : Set ℝ} (cf : Continuous f) (zj : z ∈ J)
    (sep : ∀ a b : Space, F a = F b → X a = X b → H a = H b → a = b)
    {d : ℝ} (hu : H U = d) (ht : H T = d) (hs : H S = d)
    (hz : H (f z) = d) (hw : H W = d) (hv : H V = d)
    (hn : H n = 1) (fn : F n = 0) (xn : X n = 0)
    (fv : F (V-U) = 1) (xv : X (V-U) = 0)
    (pt : 0 < X (T-U)) (ns : X (S-U) < 0)
    {m β y : ℝ} (st : F (T-U) = m) (ss : F (S-U) = m) (sz : F (f z-U) < m)
    (hy : 0 < y) (ym : y < m) (hm : m < 1) (pb : 0 < β) (b1 : β < 1)
    (cy : (1-β)*F (f z-U) + β*F (W-U) = y)
    (cx : (1-β)*X (f z-U) + β*X (W-U) = 0)
    (approach : X (W-U) = 0 → z ∈ closure {i | i ∈ J ∧ 0 < X (f i-U)}) :
    ∃ a b : ℝ, 0 < a ∧ b < 0 ∧ ∃ z' ∈ J,
      Minor.Certified ![U+a • n,T,S,f z',W+n,V+b • n] := by
  obtain ⟨q,r,l,j,a,b,pq,q1,pr,pl,pj,pa,nb,sum,height,zero,pf,px⟩ :=
    weights (g := X (W-U)) (w := F (W-U)) hy ym hm pb pt ns
  obtain ⟨cr,pi⟩ := intersections sep hu ht hs hz hw hv hn fn xn fv xv cy cx sum height zero
    (by rw [st,ss,← add_mul,sub_add_cancel,one_mul,pf]) px
  obtain ⟨v,d',core,nv,nd,zv,zd,ev,ed⟩ :=
    Triangle.crossing_rows hy (ym.trans hm) pb b1 pq pr pl pj sum cr pi
  rw [map_sub] at st ss sz
  have eT := sub_eq_iff_eq_add.mp st
  have eS := sub_eq_iff_eq_add.mp ss
  have eZ := (sub_lt_iff_lt_add.mp sz).ne
  rw [map_sub] at pt ns
  have ga := ((sub_neg.mp ns).trans (sub_pos.mp pt)).ne
  have ha : H (U+a • n) ≠ d := by simp [hu,hn,pa.ne']
  have span := full_span ha ht hs hz eT eS eZ ga nv ev
  have good : Triangle.markerReady
      (Triangle.coeff (U+a • n) T (f z) (W+n) S)
      (Triangle.coeff (U+a • n) T (f z) (W+n) (V+b • n)) := by
    rw [Triangle.coeff_unique span nv ev,Triangle.coeff_unique span nd ed]
    exact Triangle.ready_of_height core (zv.symm ▸ div_pos (sub_pos.mpr q1) pq) zd
  have xt : 0 < X (T-(U+a • n)) := by simpa [map_sub,xn] using pt
  have way : X (W+n-(U+a • n)) = X (W-U) := by simp [map_sub,xn]
  have VX : X (V+b • n-(U+a • n)) = 0 := by simpa [map_sub,xn] using xv
  by_cases on : X (W-U) = 0
  · have access : z ∈ closure {i | i ∈ J ∧ 0 < X (T-(U+a • n))*X (f i-(U+a • n))} := by
      refine closure_mono ?_ (approach on)
      rintro i ⟨hi,pi⟩
      exact ⟨hi,mul_pos xt (by simpa [map_sub,xn] using pi)⟩
    exact ⟨a,b,pa,nb,Directions.resolve_crossing span good X VX (way.trans on) cf rfl access⟩
  · have VF : F (V+b • n-(U+a • n)) = 1 := by simpa [map_sub,fn] using fv
    obtain ⟨_,mn,mz,mw,mv⟩ := off b1 cr VF VX (way ▸ on : X (W+n-(U+a • n)) ≠ 0) fn xn hn
    obtain ⟨h,hh,hex⟩ := move_tip span good mn mz mw mv pa
    exact ⟨a+h,b,hh,nb,z,zj,by rwa [add_smul,←add_assoc]⟩

end
end Tame.Arc

end
