module

public import Intrexagon.RationalFrame
public import Intrexagon.PairActivity
public import Intrexagon.SightTriple

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y v s L : ℝ} {F : Set ℝ}

def depth (J : Camera) (K : Knot) (t i : ℝ) := J.L (ray K t i)

def factor (J : Camera) (K : Knot) (t p i : ℝ) := depth J K t i * alt J K p i

def reciprocal (J : Camera) (K : Knot) (t p i : ℝ) := (factor J K t p i)⁻¹

def SameAngle (J : Camera) (K : Knot) (t p i : ℝ) :=
  depth J K t i ≠ 0 ∧ proj J K t i = proj J K t p

def Central (J : Camera) (K : Knot) (t p i : ℝ) :=
  front J K p i ∧ proj J K p i = proj J K p t

theorem depth_ct (J : Camera) (K : Knot) (t : ℝ) : Continuous (depth J K t) :=
  J.L.continuous.comp (K.continuous.sub continuous_const)

theorem angle_ct (n : depth J K t i ≠ 0) : ContinuousAt (proj J K t) i := by
  have c := (depth_ct J K t).continuousAt.inv₀ n
  have cr := K.continuous.sub (continuous_const (y := K.curve t))
  exact (c.mul (J.X.continuous.comp cr).continuousAt).prodMk_nhds
    (c.mul (J.Y.continuous.comp cr).continuousAt)

@[simp] theorem depth_self (J : Camera) (K : Knot) (t : ℝ) : depth J K t t = 0 := by
  simp [depth,ray]

theorem depth_change (J : Camera) (K : Knot) (t p i : ℝ) :
    J.L (ray K p i) = depth J K t i - depth J K t p := by
  simp only [depth,ray,map_sub,sub_sub_sub_cancel_right]

theorem faces : front J K p t ↔ depth J K t p < 0 := by
  rw [front,depth_change J K t,depth_self,zero_sub,neg_pos]

theorem center (n : depth J K t p < 0) : proj J K p t = proj J K t p := by
  have e : ray K p t = -ray K t p := by simp [ray]
  simp [proj,alt,e]

theorem factor_eq (t : ℝ) (fi : J.L (ray K p i) ≠ 0) :
    factor J K t p i = 1 + depth J K t p * alt J K p i := by
  have k : J.L (ray K p i) * alt J K p i = 1 := mul_inv_cancel₀ fi
  rw [depth_change J K t,sub_mul,sub_eq_iff_eq_add] at k
  exact k

theorem factor_lt (n : depth J K t p < 0) (fi : front J K p i)
    (fj : front J K p j) (l : alt J K p i < alt J K p j) :
    factor J K t p j < factor J K t p i := by
  rw [factor_eq _ (ne_of_gt fi),factor_eq _ (ne_of_gt fj)]
  exact add_lt_add_right (mul_lt_mul_of_neg_left l n) _

theorem read_coord (F : Space →L[ℝ] ℝ) (n : depth J K t p ≠ 0) (m : depth J K t i ≠ 0)
    (f : J.L (ray K p i) ≠ 0) :
    alt J K p i * F (ray K p i) = alt J K t p * F (ray K t p) +
    factor J K t p i * (alt J K t i * F (ray K t i) - alt J K t p * F (ray K t p)) := by
  have e : ray K p i = ray K t i - ray K t p := (sub_sub_sub_cancel_right _ _ _).symm
  have hi : (factor J K t p i) * alt J K t i = alt J K p i := by
    change (depth J K t i * _) * (depth J K t i)⁻¹ = _
    rw [mul_comm (depth _ _ _ i),mul_assoc,mul_inv_cancel₀ m,mul_one]
  have hp : (factor J K t p i) * alt J K t p = alt J K t p + alt J K p i := by
    rw [factor_eq _ f,add_mul,one_mul,mul_comm (depth _ _ _ p),mul_assoc]
    change _ + _ * (depth J K t p * (depth J K t p)⁻¹) = _
    rw [mul_inv_cancel₀ n,mul_one]
  rw [e,map_sub]
  linear_combination - F (ray K t i) * hi + F (ray K t p) * hp

theorem read (n : depth J K t p ≠ 0) (m : depth J K t i ≠ 0)
    (f : front J K p i) :
    proj J K p i = proj J K t p + factor J K t p i • (proj J K t i - proj J K t p) :=
  Prod.ext (read_coord J.X n m (ne_of_gt f)) (read_coord J.Y n m (ne_of_gt f))

theorem SameAngle.central (m : SameAngle J K t p i) (n : depth J K t p < 0)
    (f : front J K p i) : Central J K t p i := by
  refine ⟨f,?_⟩
  rw [read n.ne m.1 f,m.2,sub_self,smul_zero,add_zero,center n]

theorem Central.angle (h : Central J K t p i) (f : Faithful J) (n : depth J K t p < 0)
    (s : K.curve i ≠ K.curve t) : SameAngle J K t p i := by
  have m : depth J K t i ≠ 0 := by
    intro e
    have d := depth_change J K t p i
    rw [e,zero_sub] at d
    have k : alt J K p i = alt J K p t := by
      rw [alt,alt,d,depth_change J K t p t,depth_self,zero_sub]
    have r := Graph.same_beam f (faces.mpr n) h.1 h.2.symm
    rw [k,div_self (faces.mpr n).pos.ne',one_smul] at r
    exact s (sub_left_inj.mp r)
  refine ⟨m,?_⟩
  have a := h.2
  rw [read n.ne m h.1,center n,add_eq_left] at a
  exact sub_eq_zero.mp ((smul_eq_zero.mp a).resolve_left (mul_ne_zero m h.1.pos.ne'))

end
end Tame.Angle

end
