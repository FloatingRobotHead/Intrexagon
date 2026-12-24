module

public import Intrexagon.SplitTrack
public import Intrexagon.GapLimit
public import Intrexagon.OnLevel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Filter Topology Placed Minor Matrix
noncomputable section

def Stagger (g : ℝ → ℝ) (q s : ℝ) :=
  (q < s ∧ Minus g q ∧ Plus g s) ∨ (q = s ∧ Switch g q (-1))

variable {J : Camera} {K : Knot} {p q s b h d z a c U V H D R W M Y t : ℝ}

private theorem interp_same (x z : ℝ) : interp x z z = z := by
  unfold interp
  ring

theorem Stagger.tracks (st : Stagger (signal J K p) q s)
    (hq : AtPlane J K p q a U) (hs : AtPlane J K p s c V)
    (neg : M < 0) (pos : 0 < Y) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∃ Q : Track K p (frameAt J z z k) q (mark a (U-z) M),
      ∃ S : Track K p (frameAt J z z k) s (mark c (V-z) Y), Q.Earlier S := by
  rcases st with ⟨lt,minus,plus⟩|⟨rfl,sw⟩
  · obtain ⟨Q⟩ := Track.relative (a := z) (b := z) (dz := U-z)
      hq (minus.can neg) tendsto_id rfl (by rw [interp_same])
    obtain ⟨S⟩ := Track.relative (a := z) (b := z) (dz := V-z)
      hs (plus.can pos) tendsto_id rfl (by rw [interp_same])
    exact ⟨id,tendsto_id,Q,S,Q.earlier S lt⟩
  · have uv := mul_right_cancel₀ (Support.positive hq).ne' (hq.denom.trans hs.denom.symm)
    obtain rfl : U = V := uv
    obtain rfl : a = c := hq.horiz.symm.trans hs.horiz
    exact Track.double (a := z) hq sw (by simpa using neg) (by simpa using pos)
      (by rw [interp_same])

theorem gap_realize (bq : b < q) (sh : s < h) (h_d : h < d) (dp : d < p) (pb : p < b+1)
    (hb : AtPlane J K p b 0 z) (plus : Plus (signal J K p) b)
    (hq : AtPlane J K p q a U) (hs : AtPlane J K p s c V)
    (st : Stagger (signal J K p) q s)
    (hh : AtPlane J K p h (t*W) H) (hd : AtPlane J K p d (t*R) D)
    (pm : 0 < M) (py : 0 < Y)
    (test : Test (Gap.model a c (U-z) (V-z) (H-z) (z-D) M Y R W t)) : Minor.HasCertificate K := by
  obtain ⟨k,hk,Q,S,qs⟩ := st.tracks (z := z) hq hs (neg_neg_of_pos pm) py
  obtain ⟨T⟩ := Track.relative (a := z) (b := z) (dz := H-z) hh (Can.zero _ _) hk rfl (by simp [interp_same])
  obtain ⟨L⟩ := Track.relative (a := z) (b := z) (dz := -(z-D)) hd (Can.zero _ _) hk rfl (by rw [interp_same,neg_sub])
  obtain ⟨B⟩ := Track.relative (a := z) (b := z) (dz := 0) hb (plus.can py) hk rfl (by simp [interp_same])
  let P := Track.viewer K p J z z k
  exact Q.finish S T L P B.next qs (S.earlier T sh) (T.earlier L h_d)
    (L.earlier P dp) (P.earlier B.next pb) (add_lt_add_left bq 1) test

end
end Tame.Level

end
