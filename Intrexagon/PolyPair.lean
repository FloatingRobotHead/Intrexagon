module

public import Intrexagon.PolySurface

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Square
open WeakSakuma Turnover Poly
noncomputable section

def radial (t : ℝ) (y : Plane) : Plane := pairClip (2:ℝ)⁻¹ (1-t) y

theorem radial_spec {r : ℝ} {y : Plane} (h : 1/2 ≤ r) (k : r ≤ 1) (m : y ∈ Poly.edge) :
    ‖radial r y‖ = r ∧ annDir (radial r y) = y := by
  have n := sub_nonneg.mpr k
  have p : ‖radial r y‖ = r := by
    rw [radial,pairClip_norm (inv_pos.mpr zero_lt_two) n,edge_iff.mp m]
    exact (congrArg (clip (2:ℝ)⁻¹ (1-r)) (ann_boundary h k).symm).trans (clip_back zero_lt_two n r)
  refine ⟨p,?_⟩
  rw [annDir,p,radial]
  simpa only [inv_inv] using pairClip_back (inv_pos.mpr zero_lt_two) n y

end
end Tame.Square

namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ι : Type*} {S : Set ι} {u : ι → ℝ} {v : ι → Plane} {w : ι → Y}

theorem Writes.clip (a : Writes S w u) (k : ℝ) {g : ι → ℝ} (b : Writes S w g) :
    Writes S w (fun i => Turnover.clip k (u i) (g i)) :=
  (b.sub a).mx ((b.add a).mn (b.mul k))

theorem Writes.pairClip (a : Writes S w u) (k : ℝ) (b : Writes S w v) :
    Writes S w (fun i => Turnover.pairClip k (u i) (v i)) :=
  (a.clip k b.fst).prod (a.clip k b.snd)

end

structure Pair (d g : Plane → R3) : Prop where
  a : Disk d
  b : Disk g
  eq : EqOn d g edge
  dis : Disjoint (d '' inner) (g '' inner)

variable {d g : Plane → R3} {x y : Plane}

theorem Pair.symm (p : Pair d g) : Pair g d := ⟨p.b,p.a,p.eq.symm,p.dis.symm⟩

theorem Pair.same_rim (p : Pair d g) : d ∘ WeakSakuma.rim = g ∘ WeakSakuma.rim :=
  funext fun _ => p.eq (mem_range_self _)

theorem Pair.hit (p : Pair d g) (a : x ∈ slab) (b : y ∈ slab) :
    d x = g y ↔ x = y ∧ x ∈ edge := by
  constructor
  · intro h
    rcases slab_cases a with l|k
    · rcases slab_cases b with m|j
      · exact (disjoint_left.mp p.dis ⟨x,l,rfl⟩ ⟨y,m,h.symm⟩).elim
      have t := p.a.inj a b (h.trans (p.eq j).symm)
      exact ⟨t,t.symm ▸ j⟩
    exact ⟨p.b.inj a b ((p.eq k).symm.trans h),k⟩
  rintro ⟨rfl,k⟩
  exact p.eq k

theorem Pair.miss (p : Pair d g) : Disjoint (d '' inner) (g '' slab) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,a,rfl⟩ ⟨y,b,e⟩
  exact (inner_iff.mp a).ne (edge_iff.mp (((p.hit (inner_slab a) b).mp e.symm).2))

theorem Pair.planes (p : Pair d g) : FlatCover (d '' slab ∪ g '' slab) 2 :=
  p.a.planes.union p.b.planes

def height (x : Plane) : ℝ := min 1 (2*(1-‖x‖))
def halfShell (e : ℝ) (x : Plane) : R3 := (e * height x,annDir x)

theorem height_nonneg (a : x ∈ slab) : 0 ≤ height x :=
  le_min zero_le_one (mul_nonneg (by norm_num) (sub_nonneg.mpr a))

theorem height_zero (a : x ∈ edge) : height x = 0 := by simp [height,edge_iff.mp a]

theorem height_pos (a : x ∈ inner) : 0 < height x :=
  lt_min zero_lt_one (mul_pos (by norm_num) (sub_pos.mpr (inner_iff.mp a)))

theorem half_eq {e : ℝ} (a : x ∈ edge) : halfShell e x = (0,x) := by
  simp [halfShell,height_zero a,annDir_one (edge_iff.mp a)]

theorem height_one : height x = 1 ↔ ‖x‖ ≤ 1/2 := by
  rw [height,min_eq_left_iff,← div_le_iff₀' zero_lt_two,le_sub_comm,sub_half]

theorem height_unique (h : height x = height y) (t : annDir x = annDir y) : x = y := by
  by_cases e : height x = 1
  · rw [ann_small (height_one.mp e),ann_small (height_one.mp (h.symm.trans e))] at t
    exact (smul_right_inj two_ne_zero).mp t
  have val {z : Plane} (j : height z ≠ 1) : height z = 2*(1-‖z‖) :=
    (min_choice _ _).resolve_left j
  rw [val (fun g => e (h.trans g)),val e] at h
  exact annDir_inj (sub_right_injective (mul_left_cancel₀ two_ne_zero h)) t

theorem half_disk {e : ℝ} (k : e ≠ 0) : Disk (halfShell e) := by
  have w := Writes.ident slab id
  have a := (Writes.const slab id (1:ℝ)).sub w.norm2
  refine ⟨Continuous.continuousOn ?_,fun x _ y _ h =>
    height_unique (mul_left_cancel₀ k (congrArg Prod.fst h)) (congrArg Prod.snd h),?_⟩
  · unfold halfShell height
    exact (continuous_const.mul (continuous_const.min (continuous_const.mul
      (continuous_const.sub continuous_id.norm)))).prodMk annDir_cont
  exact (((Writes.const slab id (1:ℝ)).mn (a.mul 2)).mul e).prod
    (a.pairClip 2 w)

abbrev up := halfShell 1
abbrev down := halfShell (-1)

theorem hemispheres : Pair up down := by
  refine ⟨half_disk one_ne_zero,half_disk (neg_ne_zero.mpr one_ne_zero),
    fun x m => (half_eq m).trans (half_eq m).symm,disjoint_left.mpr ?_⟩
  rintro _ ⟨x,h,rfl⟩ ⟨y,k,l⟩
  have q : (-1:ℝ)*height y = 1*height x := congrArg Prod.fst l
  linarith [height_pos h,height_pos k]

end
end Tame.Poly

end
