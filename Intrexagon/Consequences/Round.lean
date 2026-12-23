module

public import Intrexagon.Consequences.Axes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/- A continuous binary operation with a two-sided unit makes based loops commute.
On the round complement add the first coordinates and multiply the second,
centering at the basepoint and projecting radially back onto the sphere. -/

namespace IndependentWeave
open Set Real
noncomputable section

lemma commute {Y : Type} [TopologicalSpace Y] (x : Y) (m : C(Y × Y,Y))
    (l : ∀ y, m (x,y) = y) (r : ∀ y, m (y,x) = y) (p q : Path x x) :
    (p.trans q).Homotopic (q.trans p) := by
  let c := Path.refl x
  obtain ⟨F⟩ := (Path.Homotopic.trans_refl p).trans (Path.Homotopic.refl_trans p).symm
  obtain ⟨G⟩ := (Path.Homotopic.refl_trans q).trans (Path.Homotopic.trans_refl q).symm
  have h : ((p.prod c).trans (c.prod q)).Homotopic ((c.prod q).trans (p.prod c)) := by
    rw [Path.trans_prod_eq_prod_trans,Path.trans_prod_eq_prod_trans]
    exact ⟨⟨F.toHomotopy.prodMk G.toHomotopy,fun t u hu => Prod.ext (F.prop t u hu) (G.prop t u hu)⟩⟩
  have e := (l x).symm
  have cast {z : Y} {a b : Path z z} (h : a.Homotopic b) (k : x = z) :
      (a.cast k k).Homotopic (b.cast k k) := by subst z; exact h
  have h' := cast (h.map m) e
  have a : ((p.prod c).map m.continuous).cast e e = p := by ext t; exact r _
  have b : ((c.prod q).map m.continuous).cast e e = q := by ext t; exact l _
  rwa [Path.map_trans,Path.map_trans,Path.cast_trans _ _ e e e,Path.cast_trans _ _ e e e,a,b] at h'

def rim : Set Sphere3 := {p | p.val.2 = 0}
abbrev Y := ↥(rimᶜ : Set Sphere3)
def z (x : Y) := x.val.val.1
def w (x : Y) := x.val.val.2
lemma wn (x : Y) : w x ≠ 0 := x.property
@[fun_prop] lemma cz : Continuous z := by unfold z; fun_prop
@[fun_prop] lemma cw : Continuous w := by unfold w; fun_prop

def retract (a b : ℂ) (h : b ≠ 0) : Y :=
  let d := ‖a‖^2+‖b‖^2
  have pos : 0 < d := by unfold d; positivity
  let k := 5 / √d
  have kp : 0 < k := by unfold k; positivity
  ⟨⟨(↑k*a,↑k*b),by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos kp,mul_pow]
    rw [← mul_add]
    change (5 / √d)^2*d = 25
    rw [div_pow,Real.sq_sqrt pos.le]
    field_simp; norm_num⟩,mul_ne_zero (by simpa using kp.ne') h⟩

lemma retr (x : Y) : retract (z x) (w x) (wn x) = x := by
  have e : ‖z x‖^2+‖w x‖^2 = 25 := x.val.property
  apply Subtype.ext; apply Subtype.ext
  simp [retract,e,show √(25:ℝ) = 5 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]; rfl 

def join (x : Y) : C(Y × Y,Y) where
  toFun p := retract (z p.1+z p.2-z x) (w p.1*w p.2/w x)
    (div_ne_zero (mul_ne_zero (wn _) (wn _)) (wn _))
  continuous_toFun := by
    let a (p : Y × Y) := z p.1+z p.2-z x
    let b (p : Y × Y) := w p.1*w p.2/w x
    have ca : Continuous a := by unfold a; fun_prop
    have cb : Continuous b := by unfold b; fun_prop
    have bn (p) : b p ≠ 0 := div_ne_zero (mul_ne_zero (wn _) (wn _)) (wn _)
    have d (p) : √(‖a p‖^2+‖b p‖^2) ≠ 0 := by have := bn p; positivity
    have k : Continuous (fun p => ((5 / √(‖a p‖^2+‖b p‖^2) : ℝ) : ℂ)) := by
      fun_prop (disch:=exact d)
    exact ((k.mul ca).prodMk (k.mul cb)).subtype_mk _ |>.subtype_mk _
lemma left (x y : Y) : join x (x,y) = y := by
  change retract (z x+z y-z x) (w x*w y/w x) (div_ne_zero (mul_ne_zero (wn x) (wn y)) (wn x)) = y
  simp [add_comm (z x),mul_comm (w x),wn,retr]
lemma right (x y : Y) : join x (y,x) = y := by
  change retract (z y+z x-z x) (w y*w x/w x) (div_ne_zero (mul_ne_zero (wn y) (wn x)) (wn x)) = y
  simp [wn,retr]
theorem different (e : X ≃ₜ Y) : False := by
  apply twisted
  intro x
  let m : C(X × X,X) := ⟨fun p => e.symm (join (e x) (e p.1,e p.2)),by fun_prop⟩
  exact commute x m (fun y => by simp [m,left]) (fun y => by simp [m,right])

end
