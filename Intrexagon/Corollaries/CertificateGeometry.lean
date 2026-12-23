module

public import Intrexagon.MainTheorem
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

@[expose] public section
namespace Tame.Direct
abbrev V6 := Fin 6 → Space
abbrev Form := Space →ₗ[ℝ] ℝ
end Tame.Direct

namespace Tame.Curvature
open InnerProductGeometry Real
open scoped NNReal
noncomputable section
abbrev Form := Space →ₗ[ℝ] ℝ

lemma splitAngle {v w r : Space} {a b h : ℝ} (ha : 0≤a) (hb : 0≤b) (hh : 0<h)
    (hr : r≠0) (e : h • r = a • v + b • w) :
    angle v w = angle v r + angle r w := by
  apply angle_eq_angle_add_add_angle_add_of_mem_span hr
  have mem : (⟨h,hh.le⟩ : ℝ≥0) • r ∈ Submodule.span ℝ≥0 {v,w} :=
    Submodule.mem_span_pair.mpr ⟨⟨a,ha⟩,⟨b,hb⟩,e.symm⟩
  let h' : ℝ≥0 := ⟨h,hh.le⟩
  have nz : h' ≠ 0 := fun eq => hh.ne' (congrArg (fun t : ℝ≥0 => (t:ℝ)) eq)
  exact (Submodule.smul_mem_iff (Submodule.span ℝ≥0 {v,w}) nz).mp mem

lemma roundChain {r i j k : Space} {a b c h : ℝ} (a0 : 0<a) (b0 : 0<b)
    (c0 : 0<c) (h0 : 0<h) (rel : h • (-r) = a • i + b • j + c • k)
    (F G : Form) (fi : F i=0) (fj : F j=0) (fk : F k ≠ 0)
    (gi : G i=0) (gj : G j ≠ 0) (iz : i≠0) :
    2*π < angle r i + angle i j + angle j k + angle k r := by
  let m := a • i + b • j
  have fm : F m = 0 := by simp [m,fi,fj]
  have gm : G m ≠ 0 := by simp [m,gi,b0.ne',gj,smul_eq_mul]
  have mz : m ≠ 0 := by intro z; exact gm (by rw [z,map_zero])
  have fr : F r ≠ 0 := by
    intro z
    have e := congrArg F rel
    simp [fi,fj,z,c0.ne',fk,smul_eq_mul] at e
  have rz : r≠0 := by intro z; exact fr (by rw [z,map_zero])
  have split1 := splitAngle a0.le b0.le zero_lt_one mz (by rw [one_smul] : (1:ℝ) • m = a • i + b • j)
  have split2 := splitAngle zero_le_one c0.le h0 (neg_ne_zero.mpr rz)
    (by simpa only [one_smul] using rel : h • (-r) = (1:ℝ) • m + c • k)
  have strict : angle r m < angle r i + angle i m := by
    refine (angle_le_angle_add_angle _ _ _).lt_of_ne ?_
    intro eq
    rcases (angle_eq_angle_add_angle_iff iz).mp eq with pi|mem
    · obtain ⟨_,l,hl,eq⟩ := angle_eq_pi_iff.mp pi
      apply (mul_ne_zero hl.ne fr)
      simpa [eq,smul_eq_mul] using fm
    obtain ⟨l,n,e⟩ := Submodule.mem_span_pair.mp mem
    have f := congrArg F e
    simp only [map_add,NNReal.smul_def,map_smul,smul_eq_mul,fm,fi,mul_zero,add_zero] at f
    have l0 : (l:ℝ)=0 := (mul_eq_zero.mp f).resolve_right fr
    have g := congrArg G e
    simp only [map_add,NNReal.smul_def,map_smul,smul_eq_mul,gi,l0,zero_mul,zero_add] at g
    have n0 : (n:ℝ)=0 := (mul_eq_zero.mp g).resolve_right gm
    apply iz
    simpa [NNReal.smul_def,l0,n0] using e.symm
  have weak := angle_le_angle_add_angle m j k
  rw [angle_neg_right,angle_neg_left,angle_comm m r,angle_comm r k] at split2
  linarith
end
end Tame.Curvature

namespace Tame.Hull
abbrev Six := Fin 6 → Space
def Order6 (f : Fin 6 → Fin 6) : Prop :=
  (∀ i, f i = i + f 0) ∨ (∀ i, f i = -i + f 0)
end Tame.Hull

/-! Four cuts witnessed by samples on the parameter circle.
If one pair is weak, the other pair must be strict. A zero between
two strict samples on the same side accounts for a glancing contact. -/
namespace Tame.Hull
open Set
def Wave (a b c d : ℝ) : Prop :=
  (0 < a ∧ b ≤ 0 ∧ 0 < c ∧ d ≤ 0) ∨
  (0 ≤ a ∧ b < 0 ∧ 0 ≤ c ∧ d < 0) ∨
  (a < 0 ∧ 0 ≤ b ∧ c < 0 ∧ 0 ≤ d) ∨
  (a ≤ 0 ∧ 0 < b ∧ c ≤ 0 ∧ 0 < d)

def FourCuts (K : Knot) (H : Space →ₗ[ℝ] ℝ) (s : ℝ) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ d < a+1 ∧
    Wave (H (K.curve a)-s) (H (K.curve b)-s) (H (K.curve c)-s) (H (K.curve d)-s)

def secondHull (K : Knot) : Set Space :=
  {x | ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → FourCuts K H (H x)}

def Good (h : Fin 6 → ℝ) : Prop :=
  ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ Wave (h i) (h j) (h k) (h l)

theorem Wave.turn {a b c d : ℝ} (w : Wave a b c d) : Wave b c d a := by
  unfold Wave at *
  tauto
theorem Wave.flip {a b c d : ℝ} (w : Wave a b c d) : Wave d c b a := by
  unfold Wave at *
  tauto

private def Around (a b c d : Fin 6) : Prop :=
  (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨
  (c < d ∧ d < a ∧ a < b) ∨ (d < a ∧ a < b ∧ b < c)

private theorem shift {i j k l : Fin 6} (a : i < j) (b : j < k) (c : k < l)
    (m : Fin 6) : Around (i+m) (j+m) (k+m) (l+m) := by
  unfold Around
  simp only [Fin.lt_def,Fin.val_add] at *
  omega

private theorem reflect {i j k l : Fin 6} (a : i < j) (b : j < k) (c : k < l)
    (m : Fin 6) : Around (-l+m) (-k+m) (-j+m) (-i+m) := by
  unfold Around
  simp only [Fin.lt_def,Fin.val_add,Fin.val_neg] at *
  split_ifs <;> omega

private theorem around_good {h : Fin 6 → ℝ} {i j k l : Fin 6} (s : Around i j k l)
    (w : Wave (h i) (h j) (h k) (h l)) : Good h := by
  rcases s with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact ⟨_,_,_,_,a,b,c,w⟩
  · exact ⟨_,_,_,_,a,b,c,w.turn⟩
  · exact ⟨_,_,_,_,a,b,c,w.turn.turn⟩
  · exact ⟨_,_,_,_,a,b,c,w.turn.turn.turn⟩

theorem unlabel {h : Fin 6 → ℝ} {f : Fin 6 → Fin 6}
    (ord : Order6 f) (g : Good (h ∘ f)) : Good h := by
  obtain ⟨i,j,k,l,a,b,c,w⟩ := g
  simp only [Function.comp_apply] at w
  rcases ord with e|e
  · rw [e i,e j,e k,e l] at w
    exact around_good (shift a b c _) w
  · rw [e i,e j,e k,e l] at w
    exact around_good (reflect a b c _) w.flip

theorem transfer {K : Knot} {t : Fin 6 → ℝ} (ord : StrictMono t)
    (width : t 5 < t 0 + 1) {H : Space →ₗ[ℝ] ℝ} {s : ℝ}
    (g : Good (fun i => H (K.curve (t i))-s)) : FourCuts K H s := by
  obtain ⟨i,j,k,l,a,b,c,w⟩ := g
  exact ⟨_,_,_,_,ord a,ord b,ord c,
    (ord.monotone (show l ≤ 5 by omega)).trans_lt
      (width.trans_le (add_le_add_left (ord.monotone (Fin.zero_le i)) 1)),w⟩
end Tame.Hull

namespace Tame.Hull
/-! The two heights p and q are positive multiples of the heights of the
intersections on WZ and UV. The two additional weighted sums lie on AU and ZD. -/
private theorem pick {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : 0 < a*x+b*y) : 0 < x ∨ 0 < y := by
  by_contra! h
  exact p.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le h.1)
    (mul_nonpos_of_nonneg_of_nonpos hb.le h.2))

private theorem pickWeak {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : 0 ≤ a*x+b*y) : 0 ≤ x ∨ 0 ≤ y := by
  by_contra! h
  exact p.not_gt (add_neg (mul_neg_of_pos_of_neg ha h.1) (mul_neg_of_pos_of_neg hb h.2))

private theorem blocks {h : Fin 6 → ℝ}
    (a : 0 < h 0 ∨ 0 < h 1) (b : h 1 ≤ 0 ∨ h 2 ≤ 0)
    (c : 0 ≤ h 3 ∨ 0 ≤ h 4) (d : h 4 < 0 ∨ h 5 < 0)
    (strong : (h 1 < 0 ∨ h 2 < 0) ∨ (0 < h 3 ∨ 0 < h 4)) : Good h := by
  rcases strong with b'|c'
  · rcases a with a|a <;> rcases b' with b'|b' <;> rcases c with c|c <;> rcases d with d|d
    all_goals
      first | exact False.elim (lt_asymm a b') | exact False.elim (d.not_ge c) |
        refine ⟨_,_,_,_,?_,?_,?_,Or.inr (Or.inl ⟨a.le,b',c,d⟩)⟩ <;> decide
  · rcases a with a|a <;> rcases b with b|b <;> rcases c' with c'|c' <;> rcases d with d|d
    all_goals
      first | exact False.elim (a.not_ge b) | exact False.elim (lt_asymm c' d) |
        refine ⟨_,_,_,_,?_,?_,?_,Or.inl ⟨a,b,c',d.le⟩⟩ <;> decide

private theorem negGood {h : Fin 6 → ℝ} (g : Good (fun i => -h i)) : Good h := by
  obtain ⟨i,j,k,l,a,b,c,w⟩ := g
  refine ⟨i,j,k,l,a,b,c,?_⟩
  simp only [Wave,neg_pos,neg_nonneg,neg_neg_iff_pos,neg_nonpos] at w
  unfold Wave
  tauto

private theorem combine {h : Fin 6 → ℝ} {a b c u w z r s m n t p q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u)
    (hw : 0 < w) (hz : 0 < z) (hr : 0 < r) (hs : 0 < s)
    (hm : 0 < m) (hn : 0 < n) (ht : 0 < t)
    (e : a*h 0+c*h 1 = m*p-n*q)
    (f : u*h 1+b*h 2 = q) (g : w*h 3+z*h 4 = p)
    (k : r*h 4+w*h 5 = s*q-t*p)
    (hp : 0 ≤ p) (hq : q ≤ 0) (diff : 0 < p ∨ q < 0) : Good h := by
  have pos : 0 < m*p-n*q ∧ s*q-t*p < 0 := by
    rcases diff with pos|neg
    · exact ⟨sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hn.le hq).trans_lt (mul_pos hm pos)),
        sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos hs.le hq).trans_lt (mul_pos ht pos))⟩
    exact ⟨sub_pos.mpr ((mul_neg_of_pos_of_neg hn neg).trans_le (mul_nonneg hm.le hp)),
      sub_neg.mpr ((mul_neg_of_pos_of_neg hs neg).trans_le (mul_nonneg ht.le hp))⟩
  apply blocks (pick ha hc (e.symm ▸ pos.1 : 0 < a*h 0+c*h 1))
  · by_contra! bad
    linarith [mul_pos hu bad.1,mul_pos hb bad.2]
  · exact pickWeak hw hz (g.symm ▸ hp)
  · by_contra! bad
    linarith [mul_nonneg hr.le bad.1,mul_nonneg hw.le bad.2]
  · rcases diff with pos|neg
    · exact Or.inr (pick hw hz (g.symm ▸ pos))
    left
    by_contra! bad
    linarith [mul_nonneg hu.le bad.1,mul_nonneg hb.le bad.2]

private theorem three {a b c d x y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (e : a*x+b*y = 0) (f : c*y+d*z = 0) :
    (0 < x ∧ y < 0 ∧ 0 < z) ∨ (x < 0 ∧ 0 < y ∧ z < 0) ∨ (x = 0 ∧ y = 0 ∧ z = 0) := by
  rcases lt_trichotomy y 0 with neg|eq|pos
  · exact Or.inl ⟨pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg hb neg] : 0 < a*x)
      ha.le,neg,pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg hc neg] : 0 < d*z) hd.le⟩
  · subst y
    simp [ha.ne',hd.ne'] at e f
    exact Or.inr (Or.inr ⟨e,rfl,f⟩)
  refine Or.inr (Or.inl ⟨?_,pos,?_⟩)
  · by_contra! h
    linarith [mul_nonneg ha.le h,mul_pos hb pos]
  · by_contra! h
    linarith [mul_nonneg hd.le h,mul_pos hc pos]

theorem signs {h : Fin 6 → ℝ} {a b c u w z r s m n t p q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u)
    (hw : 0 < w) (hz : 0 < z) (hr : 0 < r) (hs : 0 < s)
    (hm : 0 < m) (hn : 0 < n) (ht : 0 < t)
    (e : a*h 0+c*h 1 = m*p-n*q)
    (f : u*h 1+b*h 2 = q) (g : w*h 3+z*h 4 = p)
    (k : r*h 4+w*h 5 = s*q-t*p)
    (nonzero : (∀ i, h i = 0) → False) (opp : p*q ≤ 0) : Good h := by
  by_cases diff : p ≠ 0 ∨ q ≠ 0
  · have split : (0 ≤ p ∧ q ≤ 0 ∧ (0 < p ∨ q < 0)) ∨
        (p ≤ 0 ∧ 0 ≤ q ∧ (p < 0 ∨ 0 < q)) := by
      rcases mul_nonpos_iff.mp opp with h|h <;> grind
    rcases split with ⟨hp,hq,o⟩|⟨hp,hq,o⟩
    · exact combine ha hb hc hu hw hz hr hs hm hn ht e f g k hp hq o
    apply negGood
    apply combine (p := -p) (q := -q) ha hb hc hu hw hz hr hs hm hn ht
    · linarith
    · linarith
    · linarith
    · linarith
    · exact neg_nonneg.mpr hp
    · exact neg_nonpos.mpr hq
    · simpa using o
  push Not at diff
  rw [diff.1,diff.2,mul_zero,mul_zero,sub_zero] at e k
  rw [diff.2] at f
  rw [diff.1] at g
  rcases three ha hc hu hb e f with ⟨A,U,V⟩|⟨A,U,V⟩|⟨A,U,V⟩ <;>
    rcases three hw hz hr hw g k with ⟨W,Z,D⟩|⟨W,Z,D⟩|⟨W,Z,D⟩
  · exact ⟨0,1,2,4,by decide,by decide,by decide,Or.inl ⟨A,U.le,V,Z.le⟩⟩
  · exact ⟨0,1,2,3,by decide,by decide,by decide,Or.inl ⟨A,U.le,V,W.le⟩⟩
  · exact ⟨0,1,2,3,by decide,by decide,by decide,Or.inl ⟨A,U.le,V,W.le⟩⟩
  · exact ⟨0,1,2,3,by decide,by decide,by decide,Or.inr (Or.inr (Or.inl ⟨A,U.le,V,W.le⟩))⟩
  · exact ⟨0,1,2,4,by decide,by decide,by decide,Or.inr (Or.inr (Or.inl ⟨A,U.le,V,Z.le⟩))⟩
  · exact ⟨0,1,2,3,by decide,by decide,by decide,Or.inr (Or.inr (Or.inl ⟨A,U.le,V,W.ge⟩))⟩
  · exact ⟨0,3,4,5,by decide,by decide,by decide,Or.inr (Or.inr (Or.inr ⟨A.le,W,Z.le,D⟩))⟩
  · exact ⟨0,3,4,5,by decide,by decide,by decide,Or.inr (Or.inl ⟨A.ge,W,Z.le,D⟩)⟩
  · apply False.elim
    apply nonzero
    intro i
    fin_cases i <;> assumption
end Tame.Hull

namespace Tame.Hull
open Set Triangle Model
noncomputable section

/-- A single pair of points works for all planes meeting the closed segment. -/
def Witness (v : Six) (P Q : Space) : Prop :=
  P ≠ Q ∧ ∀ (H : Space →ₗ[ℝ] ℝ) (s : ℝ), H ≠ 0 →
    (H P-s)*(H Q-s) ≤ 0 → Good (fun i => H (v i)-s)

private theorem nonflat {v : Six}
    (sp : Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0} = ⊤)
    {H : Space →ₗ[ℝ] ℝ} (ne : H ≠ 0) (s : ℝ)
    (flat : ∀ i, H (v i)-s = 0) : False := by
  have eq (i) := sub_eq_zero.mp (flat i)
  have sub : Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0} ≤ LinearMap.ker H := by
    apply Submodule.span_le.mpr
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> simp [LinearMap.mem_ker,eq]
  rw [sp] at sub
  exact ne (LinearMap.ext fun x => sub (Submodule.mem_top (x := x)))

def mix (a b : ℝ) (X Y : Space) := (a+b)⁻¹ • (a • X + b • Y)

theorem mix_val {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X Y : Space) (H : Space →ₗ[ℝ] ℝ) (s : ℝ) :
    a*(H X-s)+b*(H Y-s) = (a+b)*(H (mix a b X Y)-s) := by
  simp only [mix,map_smul,map_add,smul_eq_mul]
  rw [mul_sub (a+b),← mul_assoc,mul_inv_cancel₀ (add_pos ha hb).ne']
  ring

private theorem distinct {A U V W Z : Space} {a u z w r b : ℝ}
    (sp : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (ha : 0 < a) (hz : 0 < z) (hw : 0 < w) (hr : 0 < r) (hb : 0 < b)
    (norm : -u+z+w-a = 1)
    (ev : V = point A U W Z (u,z,w,a)) :
    mix w z W Z ≠ mix r b U V := by
  let m := (w+z)⁻¹
  let n := (r+b)⁻¹
  have em : m*(w+z) = 1 := inv_mul_cancel₀ (add_pos hw hz).ne'
  have en : n*(r+b) = 1 := inv_mul_cancel₀ (add_pos hr hb).ne'
  have one : coeff A U W Z (mix w z W Z) = (0,m*z,m*w,0) := by
    apply coeff_unique sp
    · change -(0:ℝ)+m*z+m*w-0=1
      linarith
    · simp only [point,mix,m]; module
  have two : coeff A U W Z (mix r b U V) = (n*(b*u-r),n*b*z,n*b*w,n*b*a) := by
    apply coeff_unique sp
    · change -(n*(b*u-r))+n*b*z+n*b*w-n*b*a=1
      linear_combination n*b*norm + en
    · rw [ev]
      simp only [point,mix,n]; module
  intro same
  rw [same,two] at one
  have bad : n*b*a = 0 := congrArg (fun x : Coeff => x.2.2.2) one
  exact (mul_pos (mul_pos (inv_pos.mpr (add_pos hr hb)) hb) ha).ne' bad

set_option maxHeartbeats 1200000 in
theorem geometric_witness {v : Six} {a u w z b c x y : ℝ}
    (sp : Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0} = ⊤)
    (nv : Normal (u,z,w,a)) (nd : Normal (c,x,y,b))
    (ev : point (v 0) (v 1) (v 3) (v 4) (u,z,w,a) = v 2)
    (ed : point (v 0) (v 1) (v 3) (v 4) (c,x,y,b) = v 5)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hw : 0<w) (hz : 0<z)
    (hu : 0<b*u-a*c) (hr : 0<y*z-w*x) (ht : 0<b*w-a*y) : ∃ P Q, Witness v P Q := by
  refine ⟨_,_,distinct sp ha hz hw hu hb nv ev.symm,?_⟩
  intro H s ne meet
  let h (i : Fin 6) := H (v i)-s
  let p := w*h 3 + z*h 4
  let q := (b*u-a*c)*h 1 + b*h 2
  have red : h 2 = -u*h 1+z*h 4+w*h 3-a*h 0 := by
    simpa only [ev] using (value_of_point (A:=v 0) (U:=v 1) (W:=v 3) (Z:=v 4) H s nv)
  have blue : h 5 = -c*h 1+x*h 4+y*h 3-b*h 0 := by
    simpa only [ed] using (value_of_point (A:=v 0) (U:=v 1) (W:=v 3) (Z:=v 4) H s nd)
  apply signs (h := h) (p := p) (q := q) (mul_pos ha hb) hb (mul_pos ha hc)
    hu hw hz hr (div_pos hw ha) hb zero_lt_one (div_pos ht ha)
  · unfold p q
    linear_combination b*red
  · rfl
  · rfl
  · unfold p q
    field_simp
    linear_combination a*w*blue - b*w*red
  · exact nonflat sp ne s
  · unfold p q h
    rw [mix_val hw hz,mix_val hu hb,mul_mul_mul_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (add_pos hw hz) (add_pos hu hb)).le meet
end
end Tame.Hull

end
