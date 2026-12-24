module

public import Tame.Lift
public import Mathlib.Tactic.Module

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Lift
open Model
noncomputable section

def area (a b : ℝ × ℝ) := a.1 * b.2 - a.2 * b.1

theorem area_scaled (a b : ℝ × ℝ) (r s : ℝ) :
    area (r • a) (s • b) = r * s * area a b := by
  simp [area]
  ring

end
end Tame.Lift

namespace Tame.Model

theorem Ordered.area_ne {f : Fin 6 → ℝ × ℝ} (sec : Ordered f)
    {i j : Fin 6} (ne : i ≠ j) : Lift.area (f i) (f j) ≠ 0 := by
  unfold Lift.area
  rcases ne.lt_or_gt with lt|gt
  · rw [mul_comm (f i).2]
    exact (sec i j lt).ne'
  · rw [mul_comm (f i).2]
    exact (sub_neg.mpr (sub_pos.mp (sec j i gt))).ne

end Tame.Model

namespace Tame.Lift
open Model
noncomputable section

private theorem pos_or_exchange (U V W L : ℝ × ℝ)
    (e : U + V + W = 0) (uv : area U V ≠ 0)
    (ul : area U L ≠ 0) (vl : area V L ≠ 0) (wl : area W L ≠ 0) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a • U + b • V + L = 0) ∨
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a • V + b • W + L = 0) ∨
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a • W + b • U + L = 0) := by
  let r := area V L / area U V
  let s := -area U L / area U V
  have eq : r • U + s • V + L = 0 := by
    apply eq_neg_iff_add_eq_zero.mp
    have c := Displacement.cramer_solve (-L) (u := U) (w := V) uv
    have a : Displacement.det (-L) V = area V L := by
      simp [Displacement.det,area,sub_eq_add_neg,add_comm,mul_comm]
    have b : Displacement.det U (-L) = -area U L := by
      simp [Displacement.det,area,sub_eq_add_neg,add_comm,mul_comm]
    rw [a,b] at c
    exact c
  have nr : r ≠ 0 := div_ne_zero vl uv
  have ns : s ≠ 0 := div_ne_zero (neg_ne_zero.mpr ul) uv
  have ew : W = -(U + V) := by exact eq_neg_of_add_eq_zero_left (by rw [add_comm, e])
  have nrs : r ≠ s := by
    intro he
    apply wl
    rw [ew]
    have eL : L = r • (-(U + V)) := by
      rw [← he] at eq
      rw [smul_neg,smul_add]
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm,eq])
    rw [eL]
    simp [area]
    ring
  by_cases both : 0 < r ∧ 0 < s
  · exact Or.inl ⟨r,s,both.1,both.2,eq⟩
  rcases nrs.lt_or_gt with lt|gt
  · have neg : r < 0 := lt_of_le_of_ne (not_lt.mp fun h => both ⟨h, h.trans lt⟩) nr
    right; left
    refine ⟨s-r,-r,sub_pos.mpr lt,neg_pos.mpr neg,?_⟩
    rw [ew]
    calc
      _ = r • U + s • V + L := by module
      _ = 0 := eq
  · have neg : s < 0 := lt_of_le_of_ne (not_lt.mp fun h => both ⟨h.trans gt, h⟩) ns
    right; right
    refine ⟨-s,r-s,neg_pos.mpr neg,sub_pos.mpr gt,?_⟩
    rw [ew]
    calc
      _ = r • U + s • V + L := by module
      _ = 0 := eq

private theorem signed_area_ne {f : Fin 6 → ℝ × ℝ} (sec : Sectors f)
    {i j : Fin 6} (ne : i ≠ j) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    area (r • (orient i • f i)) (s • (orient j • f j)) ≠ 0 := by
  rw [area_scaled, area_scaled]
  exact mul_ne_zero (mul_ne_zero hr hs)
    (mul_ne_zero (mul_ne_zero (orient_ne _) (orient_ne _)) (sec.ordered.area_ne ne))

private theorem reweight {f : Fin 6 → ℝ × ℝ} {sg : Fin 6 → ℝ}
    {u v l : Fin 6} (uv : u ≠ v) (ul : u ≠ l) (vl : v ≠ l)
    (su : sg u ≠ 0) (sv : sg v ≠ 0) (sl : sg l ≠ 0)
    {a b r s : ℝ} (pa : 0 < a) (pb : 0 < b) (pr : 0 < r) (ps : 0 < s)
    (e : r • ((a * sg u) • (orient u • f u)) + s • ((b * sg v) • (orient v • f v)) +
      sg l • (orient l • f l) = 0) :
    Nonempty (Dependence f sg u v l) := by
  refine ⟨⟨uv,ul,vl,r*a,s*b,1,mul_pos pr pa,mul_pos ps pb,one_pos,su,sv,sl,?_⟩⟩
  simpa only [smul_smul, mul_assoc, one_mul] using e

theorem Dependence.exchange {f : Fin 6 → ℝ × ℝ} {sg : Fin 6 → ℝ} {u v w : Fin 6}
    (d : Dependence f sg u v w) (sec : Sectors f)
    {l : Fin 6} (ul : u ≠ l) (vl : v ≠ l) (wl : w ≠ l) (sl : sg l ≠ 0) :
    Nonempty (Dependence f sg u v l) ∨ Nonempty (Dependence f sg v w l) ∨
    Nonempty (Dependence f sg w u l) := by
  have nu := mul_ne_zero d.pa.ne' d.su
  have nv := mul_ne_zero d.pb.ne' d.sv
  have nw := mul_ne_zero d.pc.ne' d.sw
  rcases pos_or_exchange _ _ _ _ d.relation (signed_area_ne sec d.uv nu nv)
      (signed_area_ne sec ul nu sl) (signed_area_ne sec vl nv sl) (signed_area_ne sec wl nw sl)
      with ⟨_,_,pr,ps,e⟩ | ⟨_,_,pr,ps,e⟩ | ⟨_,_,pr,ps,e⟩
  · exact .inl (reweight d.uv ul vl d.su d.sv sl d.pa d.pb pr ps e)
  · exact .inr (.inl (reweight d.vw vl wl d.sv d.sw sl d.pb d.pc pr ps e))
  · exact .inr (.inr (reweight d.uw.symm wl ul d.sw d.su sl d.pc d.pa pr ps e))

theorem area_dependency (U V W : ℝ × ℝ) :
    area V W • U + area W U • V + area U V • W = 0 := by
  ext <;> simp [area] <;> ring

theorem choose_signs {f : Fin 6 → ℝ × ℝ} (sec : Ordered f)
    {u v w : Fin 6} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (other : Fin 6 → ℝ) :
    ∃ sg : Fin 6 → ℝ, (∀ i, i ≠ u → i ≠ v → i ≠ w → sg i = other i) ∧
      Nonempty (Dependence f sg u v w) := by
  let sg : Fin 6 → ℝ := fun i =>
    if i = u then area (f v) (f w) * orient u
    else if i = v then area (f w) (f u) * orient v
    else if i = w then area (f u) (f v) * orient w
    else other i
  have su : sg u = area (f v) (f w) * orient u := by simp [sg]
  have sv : sg v = area (f w) (f u) * orient v := by simp [sg,uv.symm]
  have sw : sg w = area (f u) (f v) * orient w := by simp [sg,uw.symm,vw.symm]
  refine ⟨sg,fun i hu hv hw => by simp [sg, hu, hv, hw],
    ⟨⟨uv,uw,vw,1,1,1,one_pos,one_pos,one_pos,?_,?_,?_,?_⟩⟩⟩
  · rw [su]
    exact mul_ne_zero (sec.area_ne vw) (orient_ne u)
  · rw [sv]
    exact mul_ne_zero (sec.area_ne uw.symm) (orient_ne v)
  · rw [sw]
    exact mul_ne_zero (sec.area_ne uv) (orient_ne w)
  · have sq (i : Fin 6) : orient i * orient i = 1 := by unfold orient; split <;> norm_num
    simpa only [su, sv, sw, one_mul, smul_smul, mul_assoc, sq, mul_one]
      using area_dependency (f u) (f v) (f w)

end
end Tame.Lift

end
