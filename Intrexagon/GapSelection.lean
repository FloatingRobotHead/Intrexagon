module

public import Intrexagon.GapWitness

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Filter Topology Placed Minor Matrix
noncomputable section

variable {J : Camera} {K : Knot} {p q s b h d z C U V y e : ℝ}

def stationary {t : ℕ → ℝ} (hh : AtPlane J K p h 0 y) :
    Motion J K p h 0 y 0 t :=
  ⟨fun _ => h,fun _ => y,tendsto_const_nhds,tendsto_const_nhds,
    fun _ => by simpa only [zero_mul,add_zero] using hh⟩

private theorem gap_motion (bq : b < q) (sh : s < h) (h_d : h < d) (dp : d < p) (pb : p < b+1)
    (hb : AtPlane J K p b 0 z) (plus : Plus (signal J K p) b)
    (hq : AtPlane J K p q 1 U) (hs : AtPlane J K p s C V)
    (st : Stagger (signal J K p) q s)
    {t : ℕ → ℝ} {R W : ℝ} (small : Small t)
    (T : Motion J K p h 0 y W t) (L : Motion J K p d 0 e R t)
    (hr : 0 ≤ R) (sum : R+W = 1) (side : 0 < (-C)*(W-R))
    (ph : z < y) (pd : e < z) : Minor.HasCertificate K := by
  obtain ⟨M,r,pm,pr,test⟩ := Gap.limit zero_lt_one (sub_pos.mpr ph) (sub_pos.mpr pd)
    hr sum side tendsto_const_nhds tendsto_const_nhds
    (tendsto_const_nhds (x := U-z)) (tendsto_const_nhds (x := V-z))
    (T.height.sub_const z) (L.height.const_sub z) small.1 (Eventually.of_forall small.2)
  obtain ⟨i,check,j,k,l⟩ := (test.and ((T.time.eventually_const_lt sh).and
    ((T.time.eventually_lt L.time h_d).and (L.time.eventually_lt_const dp)))).exists
  have high : AtPlane J K p (T.u i) (t i*W) (T.h i) := by
    simpa only [zero_add,mul_comm W] using T.mark i
  have low : AtPlane J K p (L.u i) (t i*R) (L.h i) := by
    simpa only [zero_add,mul_comm R] using L.mark i
  exact gap_realize bq j k l pb hb plus hq hs st high low pm (mul_pos pr (small.2 i)) check

theorem gap_positive (bq : b < q) (sh : s < h) (h_d : h < d) (dp : d < p) (pb : p < b+1)
    (hb : AtPlane J K p b 0 z) (plus : Plus (signal J K p) b)
    (hq : AtPlane J K p q 1 U) (hs : AtPlane J K p s C V)
    (st : Stagger (signal J K p) q s)
    (hh : AtPlane J K p h 0 y) (md : Moves J K p d 0 e 1)
    (pc : 0 < C) (ph : z < y) (pd : e < z) :
    Minor.HasCertificate K := by
  obtain ⟨_,sm,⟨L⟩⟩ := md.single
  exact gap_motion bq sh h_d dp pb hb plus hq hs st sm (stationary hh) L
    zero_le_one (add_zero _) (by simpa using pc) ph pd

theorem gap (bq : b < q) (sh : s < h) (h_d : h < d) (dp : d < p) (pb : p < b+1)
    (hb : AtPlane J K p b 0 z) (plus : Plus (signal J K p) b)
    (hq : AtPlane J K p q 1 U) (hs : AtPlane J K p s C V)
    (st : Stagger (signal J K p) q s)
    (hh : AtPlane J K p h 0 y) (hd : AtPlane J K p d 0 e)
    (mh : Moves J K p h 0 y 1) (md : Moves J K p d 0 e 1)
    (pc : 0 ≠ C) (ph : z < y) (pd : e < z) :
    Minor.HasCertificate K := by
  rcases pc.lt_or_gt with c|c
  · exact gap_positive bq sh h_d dp pb hb plus hq hs st hh md c ph pd
  · obtain ⟨_,sm,⟨T⟩⟩ := mh.single
    exact gap_motion bq sh h_d dp pb hb plus hq hs st sm T (stationary hd)
      le_rfl (zero_add _) (by simpa using c) ph pd

end
end Tame.Level

end
