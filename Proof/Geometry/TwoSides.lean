module

public import PlaneSide
public import TwoActive

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Rear.Sides
open Set Filter Topology
noncomputable section
variable {K : Knot} {P : Set Space}

def sign (b : Bool) (z : ℝ) := if b then 0 ≤ z else z ≤ 0

theorem transfer (A : PlaneEquation P) {X : Space} {t : ℝ} (hx : X ∈ P)
    (ne : X ≠ K.curve t) (h : WeakPlaneSide K P X t)
    (G : Space →ₗ[ℝ] ℝ) (c : ℝ) (gx : G X = c) (gt : G (K.curve t) = c) :
    ∃ b, ∀ᶠ s in 𝓝 t, sign b (G (K.curve s) - c) := by
  obtain ⟨F,ft,⟨C,hC,nc⟩,near⟩ := h
  let Y := K.curve t - X
  let V := C-X
  have ny : Y ≠ 0 := sub_ne_zero.mpr ne.symm
  have hy : A.H Y = 0 := A.diff hx near.self_of_nhds.1
  have hv : A.H V = 0 := A.diff hx hC
  have gy : G Y = 0 := by unfold Y; rw [map_sub,gt,gx,sub_self]
  let r := G V / F V
  have eq (Z : Space) (hz : A.H Z = 0) : G Z = F Z * r := by
    have span : F V • Z - F Z • V ∈ Submodule.span ℝ {Y} :=
      Arc.lateral_zero (X := F) A.nonzero hy ny ft hv nc
        (by rw [map_sub,map_smul,map_smul,hz,hv,smul_zero,smul_zero,sub_self])
        (by rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
    obtain ⟨d,e⟩ := Submodule.mem_span_singleton.mp span
    have g := congrArg G e
    rw [map_smul,gy,smul_zero,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at g
    unfold r
    rw [← mul_div_assoc,eq_div_iff nc,mul_comm (G Z)]
    exact sub_eq_zero.mp g.symm
  rcases le_total 0 r with pos|neg
  · refine ⟨true,near.mono fun s hs => ?_⟩
    rw [← gx,← map_sub,eq _ (A.diff hx hs.1)]
    exact mul_nonneg hs.2 pos
  refine ⟨false,near.mono fun s hs => ?_⟩
  rw [← gx,← map_sub,eq _ (A.diff hx hs.1)]
  exact mul_nonpos_of_nonneg_of_nonpos hs.2 neg

def coord (k : Fin 3) : Space →ₗ[ℝ] ℝ where
  toFun x := x k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def slope (i k : Fin 3) (X Y : Space) : ℝ := (Y k - X k)/(Y i - X i)
def form (i k : Fin 3) (X Y : Space) := coord k - slope i k X Y • coord i

theorem form_apply (i k : Fin 3) (X Y Z : Space) :
    form i k X Y Z = Z k - slope i k X Y * Z i := rfl

theorem equal (i k : Fin 3) (X Y : Space) (lt : X i < Y i) :
    form i k X Y Y = form i k X Y X := by
  have eq : slope i k X Y * (Y i - X i) = Y k - X k := div_mul_cancel₀ _ (sub_ne_zero.mpr lt.ne')
  rw [form_apply,form_apply]
  linarith

theorem cross {u v : Bool} {m n c d a b x y : ℝ}
    (ab : a < b) (ay : a < y) (xb : x < b) (xy : x < y)
    (ha : sign u ((m*a+c) - (n*a+d))) (hx : sign u ((n*x+d) - (m*x+c)))
    (hb : sign v ((m*b+c) - (n*b+d))) (hy : sign v ((n*y+d) - (m*y+c))) :
    m = n ∧ c = d := by
  have bound {m n c d a b x y : ℝ}
      (ab : a < b) (ay : a < y) (xb : x < b) (xy : x < y)
      (ha : sign u ((m*a+c) - (n*a+d))) (hx : sign u ((n*x+d) - (m*x+c)))
      (hb : sign v ((m*b+c) - (n*b+d))) (hy : sign v ((n*y+d) - (m*y+c))) :
      m ≤ n ∧ (m = n → c ≤ d) := by
    obtain ⟨p,pb,py,hp⟩ : ∃ p, p < b ∧ p < y ∧ n*p+d ≤ m*p+c := by
      cases u
      · exact ⟨x,xb,xy,sub_nonpos.mp hx⟩
      exact ⟨a,ab,ay,sub_nonneg.mp ha⟩
    obtain ⟨q,pq,hq⟩ : ∃ q, p < q ∧ m*q+c ≤ n*q+d := by
      cases v
      · exact ⟨b,pb,sub_nonpos.mp hb⟩
      exact ⟨y,py,sub_nonneg.mp hy⟩
    refine ⟨le_of_not_gt fun h => ?_, fun e => (add_le_add_iff_left _).mp (e ▸ hq : n*q+c ≤ n*q+d)⟩
    linarith only [hp,hq,mul_lt_mul_of_pos_right h (sub_pos.mpr pq)]
  obtain ⟨mn,cd⟩ := bound ab ay xb xy ha hx hb hy
  obtain ⟨nm,dc⟩ := bound xy xb ay ab hx ha hy hb
  have eq := mn.antisymm nm
  exact ⟨eq,(cd eq).antisymm (dc eq.symm)⟩

def Tests (i : Fin 3) (u v : Fin 3 → Bool) (A B X Y : Space) : Prop :=
  A i < Y i ∧ X i < B i ∧ ∀ k,
    sign (u k) (form i k A B X - form i k A B A) ∧
    sign (v k) (form i k A B Y - form i k A B A)

theorem compare {i : Fin 3} {u v : Fin 3 → Bool} {A B X Y : Space}
    (ab : A i < B i) (xy : X i < Y i)
    (h : Tests i u v A B X Y) (g : Tests i u v X Y A B) :
    axisLine A (B-A) = axisLine X (Y-X) := by
  have eq (k) : slope i k A B = slope i k X Y ∧ form i k A B A = form i k X Y X := by
    have a : slope i k A B * A i + form i k A B A = A k := by rw [form_apply]; ring
    have b : slope i k A B * B i + form i k A B A = B k := by
      rw [← equal i k A B ab,form_apply]; ring
    have x : slope i k X Y * X i + form i k X Y X = X k := by rw [form_apply]; ring
    have y : slope i k X Y * Y i + form i k X Y X = Y k := by
      rw [← equal i k X Y xy,form_apply]; ring
    apply cross (u := u k) (v := v k) ab h.1 h.2.1 xy
    · rw [a,← sub_sub,← form_apply]; exact (g.2.2 k).1
    · rw [x,← sub_sub,← form_apply]; exact (h.2.2 k).1
    · rw [b,← sub_sub,← form_apply]; exact (g.2.2 k).2
    · rw [y,← sub_sub,← form_apply]; exact (h.2.2 k).2
  have belong (Z : Space) (hz : ∀ k, form i k X Y Z = form i k X Y X) :
      Z ∈ axisLine A (B-A) := by
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(Z i - A i)/(B i - A i),?_⟩
    ext k
    have e : form i k A B Z = form i k A B A := by
      rw [(eq k).2,← hz k,form_apply,form_apply,(eq k).1]
    rw [form_apply,form_apply] at e
    change (Z i - A i)/(B i - A i) * (B k - A k) = Z k - A k
    calc
      _ = slope i k A B * (Z i - A i) := by unfold slope; ring
      _ = _ := by linarith
  have ne : X ≠ Y := fun e => xy.ne (congrArg (fun z : Space => z i) e)
  exact (chord_line (belong X (fun _ => rfl)) (belong Y (fun k => equal i k X Y xy)) ne).symm

end
end Tame.Ray.Box.Rear.Sides

end
