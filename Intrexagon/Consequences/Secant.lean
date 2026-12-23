module

public import Intrexagon.Consequences.CutGeometry
public import Intrexagon.Consequences.Angles

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace IndependentIntrexagon.Direct
open Triangle Hull Set Real
noncomputable section

def Alternates (v : Six) := ∃ (H : Form) (s : ℝ),
  s < H (v 0) ∧ H (v 1) < s ∧ s < H (v 2) ∧ H (v 3) < s ∧ s < H (v 4) ∧ H (v 5) < s

def Facts (v : Six) := (∃ P Q, Witness v P Q) ∧ Alternates v ∧
    interiorSix (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) < 2*π

lemma weighted {A B C : Space} {a b c : ℝ} (ha : 0<a) (hc : 0<c)
    (sum : b = a+c) (e : b • B = a • A + c • C) (ne : A ≠ C) : Sbtw ℝ A B C := by
  subst b
  have h := add_pos ha hc
  refine sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨c/(a+c),
    ⟨div_pos hc h,(div_lt_one h).mpr (by linarith)⟩,?_⟩,ne⟩
  apply (smul_right_injective Space h.ne')
  dsimp only
  rw [AffineMap.lineMap_apply_module,e,smul_add,smul_smul,smul_smul,
    mul_div_cancel₀ _ h.ne',mul_sub,mul_one,mul_div_cancel₀ _ h.ne',add_sub_cancel_right]

lemma mix_eq {a b : ℝ} (ha : 0<a) (hb : 0<b) (X Y : Space) :
    (a+b) • mix a b X Y = a • X + b • Y :=
  smul_inv_smul₀ (add_pos ha hb).ne' _

lemma inside {a b : ℝ} {X Y : Space} (ha : 0<a) (hb : 0<b) (ne : X ≠ Y) :
    Sbtw ℝ X (mix a b X Y) Y := weighted ha hb rfl (mix_eq ha hb X Y) ne

lemma divPoint {A B C : Space} {a b c : ℝ} (ha : 0<a) (hc : 0<c)
    (sum : b = a+c) (e : b • B = a • A + c • C) (ne : B ≠ C ∨ A ≠ B) : Sbtw ℝ A B C := by
  apply weighted ha hc sum e
  rintro rfl
  rw [← add_smul,← sum] at e
  have eq := smul_right_injective Space (show b ≠ 0 by linarith) e
  exact ne.elim (· eq) (· eq.symm)

lemma mix_zero {a b : ℝ} (ha : 0<a) (hb : 0<b) (X Y : Space) (F : Form) (t : ℝ)
    (e : a*(F X-t)+b*(F Y-t)=0) : F (mix a b X Y)-t = 0 :=
  (mul_eq_zero.mp ((mix_val ha hb X Y F t).symm.trans e)).resolve_left (add_pos ha hb).ne'

-- The two interior division points p,q lie on edges WZ,UV. The outer
-- points i,j on AU,ZD satisfy i < p < q < j along their common line.
theorem fromFrame {v : Six} {a u w z b c x y : ℝ}
    (inj : Function.Injective v)
    (sp : Basis4 (v 0) (v 1) (v 3) (v 4))
    (nv : Normal (u,z,w,a)) (nd : Normal (c,x,y,b))
    (ev : point (v 0) (v 1) (v 3) (v 4) (u,z,w,a) = v 2)
    (ed : point (v 0) (v 1) (v 3) (v 4) (c,x,y,b) = v 5)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hw : 0<w) (hz : 0<z)
    (hu : 0<b*u-a*c) (hr : 0<y*z-w*x) (ht : 0<b*w-a*y) : Facts v := by
  let i := mix b c (v 0) (v 1)
  let q := mix (b*u-a*c) b (v 1) (v 2)
  let p := mix w z (v 3) (v 4)
  let j := mix (y*z-w*x) w (v 4) (v 5)
  have test (A U W Z : ℝ) :
      ∃ (H : Form) (s : ℝ), H (v 0)-s=A ∧ H (v 1)-s=U ∧ H (v 3)-s=W ∧ H (v 4)-s=Z ∧
        H (v 2)-s= -u*U+z*Z+w*W-a*A ∧ H (v 5)-s= -c*U+x*Z+y*W-b*A := by
    obtain ⟨H,s,h,k,l,m⟩ := heights sp A U W Z
    refine ⟨H,s,h,k,l,m,?_,?_⟩
    · rw [← ev,value_of_point H s nv,h,k,l,m]
    rw [← ed,value_of_point H s nd,h,k,l,m]
  obtain ⟨F,t,f0,f1,f3,f4,f2,f5⟩ := test 0 0 z (-w)
  obtain ⟨G,s,g0,g1,g3,g4,g2,g5⟩ := test c (-b) 0 0
  have fp : F p-t=0 := by apply mix_zero hw hz; rw [f3,f4]; ring
  have fq : F q-t=0 := by apply mix_zero hu hb; rw [f1,f2]; ring
  have gp : G p-s=0 := by apply mix_zero hw hz; rw [g3,g4]; ring
  have gq : G q-s=0 := by apply mix_zero hu hb; rw [g1,g2]; ring
  obtain ⟨H,d,h0,h1,h3,h4,h2,_⟩ := test 1 0 0 0
  have diff : p ≠ q := by
    have hp : H p-d=0 := by apply mix_zero hw hz; rw [h3,h4]; ring
    intro e
    rw [e] at hp
    have k := mix_val hu hb (v 1) (v 2) H d
    change _ = _ * (H q-d) at k
    rw [hp,h1,h2] at k
    linarith [mul_pos hb ha]
  refine ⟨geometric_witness sp nv nd ev ed ha hb hc hw hz hu hr ht diff,
    ⟨G-F,s-t,?_⟩,?_⟩
  · simp only [LinearMap.sub_apply]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  change -u+z+w-a = 1 at nv
  change -c+x+y-b = 1 at nd
  have r : Sbtw ℝ i p q := by
    apply divPoint (b:=b*(w+z)) (mul_pos ha (add_pos hb hc)) (add_pos hu hb)
    · linear_combination b*nv
    · unfold i p q
      rw [mul_smul,mix_eq hw hz,mul_smul,mix_eq hb hc,mix_eq hu hb,←ev]
      simp only [point]; module
    exact Or.inl diff
  have t' : Sbtw ℝ p q j := by
    apply divPoint (b:=w*(b*u-a*c+b)) (mul_pos ht (add_pos hw hz)) (mul_pos ha (add_pos hr hw))
    · linear_combination a*w*nd - b*w*nv
    · unfold p q j
      rw [mul_smul,mix_eq hu hb,mul_smul,mix_eq hw hz,mul_smul,mix_eq hr hw,←ev,←ed]
      simp only [point]; module
    exact Or.inr diff
  exact angleBound (inside hb hc (inj.ne (by decide))) (inside hu hb (inj.ne (by decide)))
    (inside hw hz (inj.ne (by decide))) (inside hr hw (inj.ne (by decide))) r t'
    (strictCorner F G (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
end
end IndependentIntrexagon.Direct

end
