module

public import Intrexagon.HullTriangle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Slice
open Set Filter Topology Placed Chord Support Level Graph
noncomputable section

variable {S A B H : Set Pt} {z q d v : Pt} {σ m s x y r : ℝ}

def X (σ : ℝ) (p : Pt) := σ * p.1

theorem rep (n : σ ≠ 0) (φ : Pt →L[ℝ] ℝ) (z : Pt) :
    φ z = φ (σ⁻¹,0) * X σ z + φ (0,1) * z.2 := by
  have e : X σ z • ((σ⁻¹,0) : Pt) + z.2 • ((0,1) : Pt) = z := by
    ext <;> simp [X]
    field_simp
  calc
    _ = φ (X σ z • ((σ⁻¹,0) : Pt) + z.2 • ((0,1) : Pt)) := congrArg φ e.symm
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm (X σ z),mul_comm z.2]

theorem support (c : Convex ℝ H) (o : (0:Pt) ∈ H) (n : σ ≠ 0)
    (md : d ∈ H) (xz : 0 < X σ z) (xd : X σ z < X σ d)
    (mq : q ∈ H) (eq : X σ q = X σ z) (above : z.2 < q.2) (out : z ∉ interior H) :
    ∃ s : ℝ, ∀ t ∈ H, z.2 + s * (X σ t - X σ z) ≤ t.2 := by
  by_cases big : (interior H).Nonempty
  · obtain ⟨φ,a⟩ := supports_at c big out
    let A := φ (σ⁻¹,0)
    let B := φ (0,1)
    have le (t) (m : t ∈ H) : A * X σ t + B * t.2 ≤ A * X σ z + B * z.2 := by
      rw [← rep n,← rep n]
      exact a.le t m
    have b : B < 0 := by
      have l := le q mq
      rw [eq] at l
      have y : B ≤ 0 := le_of_not_gt fun p =>
        (le_of_add_le_add_left l).not_gt (mul_lt_mul_of_pos_left above p)
      apply y.lt_of_ne
      intro zero
      have v := le 0 o
      have k := le d md
      rw [zero,zero_mul,zero_mul,add_zero,add_zero,show X σ 0 = 0 by simp [X],mul_zero] at v
      rw [zero,zero_mul,zero_mul,add_zero,add_zero] at k
      have a0 : A = 0 := by
        rcases lt_trichotomy A 0 with l|l|l
        · exact (v.not_gt (mul_neg_of_neg_of_pos l xz)).elim
        · exact l
        exact (k.not_gt (mul_lt_mul_of_pos_left xd l)).elim
      obtain ⟨t,m⟩ := big
      have e := a.lt _ m
      rw [rep n φ t,rep n φ z] at e
      change A * _ + B * _ < A * _ + B * _ at e
      simp [a0,zero] at e
    refine ⟨A / (-B),fun t m => ?_⟩
    have g := le t m
    have p := neg_pos.mpr b
    rw [← le_sub_iff_add_le',div_mul_eq_mul_div,div_le_iff₀ p]
    rw [mul_sub,mul_comm (t.2-z.2),neg_mul,mul_sub,neg_sub,sub_le_iff_le_add,
      sub_add_eq_add_sub,le_sub_iff_add_le]
    exact g.trans_eq (add_comm _ _)
  refine ⟨q.2 / X σ q,fun t m => ?_⟩
  have k := Section.collinear c big o mq m
  rw [sub_zero,sub_zero,det,sub_eq_zero] at k
  have xq : 0 < X σ q := eq.symm ▸ xz
  have y : q.2 / X σ q * X σ t = t.2 := by
    rw [div_mul_eq_mul_div,div_eq_iff xq.ne',X,X,mul_left_comm,← k,mul_comm t.2,mul_assoc]
  rw [mul_sub,y,← eq,div_mul_cancel₀ _ xq.ne',add_sub_left_comm]
  exact add_le_of_nonpos_right (sub_nonpos.mpr above.le)

theorem above_plane (c : ∀ t ∈ S, r + s * X σ t ≤ t.2) (p : z ∈ interior (convexHull ℝ S)) :
    r + s * X σ z < z.2 := by
  have cv : Convex ℝ {t : Pt | r + s * X σ t ≤ t.2} := by
    simpa only [form_apply,X,neg_mul,mul_assoc,one_mul,neg_add_eq_sub,le_sub_iff_add_le] using
      convex_halfSpace_ge (form (-s * σ) 1).isLinear r
  have l := convexHull_min (show S ⊆ {t : Pt | r + s * X σ t ≤ t.2} from fun _ m => c _ m) cv
  have ct : Continuous (fun t : ℝ => (z.1,t)) := continuous_const.prodMk continuous_id
  have h : ∀ᶠ t in 𝓝 z.2, (z.1,t) ∈ convexHull ℝ S :=
    (ct.tendsto z.2).eventually (mem_interior_iff_mem_nhds.mp p)
  obtain ⟨t,ht,lt⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Iio z.2))).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact lt_of_le_of_lt (show r + s * X σ z ≤ t from l (a := (z.1,t)) ht) lt

end
end Tame.Slice

end
