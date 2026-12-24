module

public import Intrexagon.PolyInverse
public import Intrexagon.PLLimit
public import FlatLoose
public import Intrexagon.CoatSphere

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

abbrev cube := Metric.sphere (0:R3) 1
abbrev Shell := UnitShell R3
abbrev inner := ball (0:Plane) 1
abbrev edge := range rim

theorem cube_iff {x : R3} : x ∈ cube ↔ ‖x‖ = 1 := by simp [cube]
theorem inner_iff {x : Plane} : x ∈ inner ↔ ‖x‖ < 1 := by simp [inner]
theorem edge_iff {x : Plane} : x ∈ edge ↔ ‖x‖ = 1 := by
  constructor
  · rintro ⟨i,rfl⟩; exact rim_norm i
  intro e
  have b : 0 < ‖x‖ := by linarith
  exact ⟨angle x b,by rw [rim_angle,e,inv_one,one_smul]⟩

theorem inner_slab : inner ⊆ slab := fun _ m => (inner_iff.mp m).le
theorem slab_cases {x : Plane} (m : x ∈ slab) : x ∈ inner ∨ x ∈ edge :=
  (show ‖x‖ ≤ 1 from m).lt_or_eq.imp inner_iff.mpr edge_iff.mpr
theorem slab_closedBall : slab = closedBall (0:Plane) 1 := by
  ext; simp [slab,mem_closedBall]
theorem slab_compact : IsCompact slab := slab_closedBall.symm ▸ isCompact_closedBall _ _
theorem slab_convex : Convex ℝ slab := slab_closedBall.symm ▸ convex_closedBall _ _
theorem zero_inner : (0:Plane) ∈ inner := by simp [inner]
theorem slab_nhds {x : Plane} (h : x ∈ inner) : slab ∈ 𝓝 x := mem_of_superset (isOpen_ball.mem_nhds h) inner_slab
theorem square_inverse {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Plane → Y}
    (p : Form slab f) (c : ContinuousOn f slab) (i : InjOn f slab) : Writes slab f id :=
  inverse_convex p c i slab_convex ⟨0,mem_interior_iff_mem_nhds.mpr (slab_nhds zero_inner)⟩

def flip (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

theorem flip_sq (a x : ℝ) : flip a * (flip a * x) = x := by unfold flip; split <;> ring

theorem flip_big (a : ℝ) : -1 < flip a * a := by unfold flip; split <;> linarith

def orient (p x : R3) : R3 := (flip p.1 * x.1,flip p.2.1 * x.2.1,flip p.2.2 * x.2.2)

theorem orient_sq (p x : R3) : orient p (orient p x) = x := by
  simp [orient,flip_sq]

theorem orient_cont (p : R3) : Continuous (orient p) := by unfold orient; fun_prop

theorem orient_form (p : R3) : Form univ (orient p) := by
  have h := Writes.ident (univ : Set R3) id
  exact (h.fst.mul _).prod ((h.snd.fst.mul _).prod (h.snd.snd.mul _))

theorem orient_norm (p x : R3) : ‖orient p x‖ = ‖x‖ := by
  have h (a : ℝ) : |flip a| = 1 := by unfold flip; split <;> simp
  simp [orient,Prod.norm_def,Real.norm_eq_abs,h]

def top (u : Plane) : ℝ := max 0 (max u.1 u.2)
def diff (x : R3) : Plane := (x.2.1 - x.1,x.2.2 - x.1)
def out (x : R3) : R3 := (x.1 + top (diff x) - 1, diff x)
def back (x : R3) : R3 :=
  let a := x.1 + 1 - top x.2
  (a,x.2.1 + a,x.2.2 + a)

theorem back_out (x : R3) : back (out x) = x := by
  ext <;> simp only [back,out,diff] <;> ring

theorem out_back (x : R3) : out (back x) = x := by
  have e : diff (back x) = x.2 := by ext <;> simp [diff,back]
  rw [out,e]
  exact Prod.ext (by simp [back]) rfl

def straighten (p : R3) : R3 ≃ₜ R3 where
  toFun x := out (orient p x)
  invFun x := orient p (back x)
  left_inv x := by dsimp; rw [back_out,orient_sq]
  right_inv x := by dsimp; rw [orient_sq,out_back]
  continuous_toFun := by
    refine Continuous.comp (g := out) ?_ (orient_cont p)
    unfold out top diff
    fun_prop
  continuous_invFun := by
    apply (orient_cont p).comp
    unfold back top
    fun_prop

theorem straighten_form (p : R3) : Form univ (straighten p) ∧ Form univ (straighten p).symm := by
  have f := orient_form p
  have g := (f.snd.fst.sub f.fst).prod (f.snd.snd.sub f.fst)
  have z := Writes.const univ (id : R3 → R3) (0:ℝ)
  have a := Writes.const univ (id : R3 → R3) (1:ℝ)
  have h := Writes.ident (univ : Set R3) id
  have b := (h.fst.add a).sub (z.mx (h.snd.fst.mx h.snd.snd))
  exact ⟨((f.fst.add (z.mx (g.fst.mx g.snd))).sub a).prod g,
    f.comp (b.prod ((h.snd.fst.add b).prod (h.snd.snd.add b))) (mapsTo_univ _ _)⟩

theorem norm_one {x y z : ℝ} (a : -1 < x) (b : -1 < y) (c : -1 < z) :
    ‖((x,y,z):R3)‖ = 1 ↔ x + top (y-x,z-x) - 1 = 0 := by
  simp only [Prod.norm_mk,Real.norm_eq_abs,top]
  rw [sub_eq_zero,add_max,add_zero,add_max,add_sub_cancel,add_sub_cancel]
  have e : max (-x) (max (-y) (-z)) < 1 :=
    max_lt (neg_lt.mp a) (max_lt (neg_lt.mp b) (neg_lt.mp c))
  simp only [abs_eq_max_neg]
  rw [max_max_max_comm y (-y),max_max_max_comm x (-x),max_eq_iff]
  exact ⟨fun h => (h.resolve_right (fun m => e.ne m.1)).1,fun h => .inl ⟨h,e.le.trans h.ge⟩⟩

theorem straighten_at (p : R3) : Sides.LocalPlane cube (straighten p) p := by
  have t := orient_cont p
  filter_upwards [(t.fst.tendsto p).eventually (lt_mem_nhds (flip_big p.1)),
    (t.snd.fst.tendsto p).eventually (lt_mem_nhds (flip_big p.2.1)),
    (t.snd.snd.tendsto p).eventually (lt_mem_nhds (flip_big p.2.2))] with x a b c
  rw [cube_iff,← orient_norm p x]
  exact norm_one a b c

end
end Tame.Poly

end
