module

public import Intrexagon.GlideRoom

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Metric Turn Stack Flow
noncomputable section

variable {f : ℝ → Strip} {I D H : Set ℝ} {u v : Z} {i j x y t a c : ℝ} {M : Strip ≃ₜ Strip}
  {ρ : ℝ → ℝ} {A : Set Z}

def reach (ρ : ℝ → ℝ) (u : Z) (B : Set Strip) (p : Strip) : ℝ :=
  max 0 (min (ρ p.1 - dist p.2 u) (infDist p B))

theorem reach_cont (s : Radius A a ρ) (u : Z) (B : Set Strip) : Continuous (reach ρ u B) :=
  continuous_const.max (((s.cont.comp continuous_fst).sub
    (continuous_snd.dist continuous_const)).min (continuous_infDist_pt B))

theorem reach_lip (ρ : ℝ → ℝ) (u : Z) (B : Set Strip) (p q : Strip) (h : p.1 = q.1) :
    |reach ρ u B p - reach ρ u B q| ≤ dist p.2 q.2 := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [h,sub_sub_sub_cancel_left]
    exact (abs_dist_sub_le q.2 p.2 u).trans_eq (dist_comm _ _)
  have r := (lipschitz_infDist_pt B).dist_le_mul p q
  simpa only [Real.dist_eq,Prod.dist_eq (x := p),h,dist_self,max_eq_right dist_nonneg,
    NNReal.coe_one,one_mul] using r

def step (f : ℝ → Strip) (t c : ℝ) (ρ : ℝ → ℝ) (i : ℝ) : ℝ :=
  c * max 0 (ρ (f i).1 - dist (f i).2 (f t).2)

structure Glide (f : ℝ → Strip) (I D H : Set ℝ) (t : ℝ) (v : Z) (A : Set Z)
    (ρ : ℝ → ℝ) (c : ℝ) (M : Strip ≃ₜ Strip) : Prop where
  route : Route f I D H t v
  radius : Radius A (f t).1 ρ
  clear : ClearRadius f I D H t v ρ
  pos : 0 < c
  small : c ≤ 1
  norm : c * ‖v‖ < 1
  approx : PL.Made M
  height : ∀ p, (M p).1 = p.1
  fix : ∀ i ∈ H, M (f i) = f i
  shift : ∀ i ∈ D, (M (f i)).2 = (f i).2 + step f t c ρ i • v

theorem Route.move (r : Route f I D H t v) :
    ∃ A ρ c M, Glide f I D H t v A ρ c M := by
  obtain ⟨A,ρ,s,g⟩ := r.room
  let c := (2*‖v‖+1)⁻¹
  have pos : 0 < c := by unfold c; positivity
  have e : c * (2*‖v‖+1) = 1 := inv_mul_cancel₀ (by positivity)
  have n := mul_nonneg pos.le (norm_nonneg v)
  have sm : c ≤ 1 := by linarith only [e,n]
  let a := reach ρ (f t).2 (f '' H)
  have bound (x : Strip) : a x ≤ 1 := by
    apply max_le zero_le_one
    exact (min_le_left _ _).trans ((sub_le_self _ dist_nonneg).trans (s.bound _))
  let w : Strip → Z := fun x => (c * a x) • v
  have l (x y : Strip) (h : x.1 = y.1) : 2 * dist (w x) (w y) ≤ dist x.2 y.2 := by
    have j : 2*c*‖v‖ ≤ 1 := by linarith only [e,pos]
    dsimp only [w]
    rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_pos pos]
    calc
      _ = 2*c*‖v‖ * |a x-a y| := by ring
      _ ≤ _ := (mul_le_of_le_one_left (abs_nonneg _) j).trans (reach_lip _ _ _ x y h)
  have bd (x) : ‖w x‖ ≤ c * ‖v‖ := by
    dsimp only [w]
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg pos.le (show 0 ≤ a x from le_max_left _ _))]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right pos.le (bound x)) (norm_nonneg _)
  obtain ⟨M,y,m⟩ := horizontal_map (w:=w)
    ((continuous_const.mul (reach_cont s (f t).2 (f '' H))).smul continuous_const) bd l
  refine ⟨A,ρ,c,M,r,s,g,pos,sm,by linarith only [e,pos,n],y,fun x => by rw [m],?_,?_⟩
  · intro i mi
    have z : a (f i) = 0 := by
      dsimp only [a]
      rw [reach,infDist_zero_of_mem (mem_image_of_mem f mi),
        max_eq_left (min_le_right _ _)]
    rw [m]
    change ((f i).1,(f i).2+(c*a (f i)) • v) = f i
    rw [z,mul_zero,zero_smul,add_zero]
  intro i mi
  have x : ρ (f i).1 - dist (f i).2 (f t).2 ≤ infDist (f i) (f '' H) := by
    rcases le_or_gt (ρ (f i).1) (dist (f i).2 (f t).2) with l|l
    · exact (sub_nonpos.mpr l).trans infDist_nonneg
    exact (sub_le_self _ dist_nonneg).trans
      (g i mi ((s.pos _).mp (dist_nonneg.trans_lt l)) l.le).1.le
  rw [m]
  simp only [w,a,reach,step,min_eq_left x]

end
end Tame.Angle

end
