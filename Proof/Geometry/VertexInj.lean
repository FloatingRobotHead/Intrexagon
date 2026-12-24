module
public import TetraStar

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal unitInterval
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

def closedStar (v : D.V) : Set H.B.X :=
  {x | ∃ y ∈ D.star v, ∀ i, x ∈ D.star i → y ∈ D.star i}

def starTip (v : D.V) : H.B.X :=
  D.e (D.tip v)

theorem tip_face (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) :
    StarGraph.SameFace (D.tip v) (D.e.symm x) := by
  obtain ⟨y,hy,sub⟩ := h
  refine ⟨D.e.symm y,fun i hi => ⟨?_,?_⟩⟩
  · exact ite_eq_right (fun eq : i = v => (D.in_star_iff y v).mp hy (eq ▸ hi))
  exact by_contra fun n => (D.in_star_iff y i).mp (sub i ((D.in_star_iff x i).mpr n)) hi

def starRay (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) (t : I) : H.B.X :=
  D.e (StarGraph.line (D.tip v) (D.e.symm x) (D.tip_face v x h) t)

theorem starRay_coord (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) (t : I) (i : D.V) :
    (D.e.symm (D.starRay v x h t)).val i =
      (1 - t.val) * (if i = v then 1 else 0) + t.val * (D.e.symm x).val i := by
  rw [starRay,D.e.symm_apply_apply]
  rfl

@[simp] theorem starRay_zero (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) :
    D.starRay v x h 0 = D.starTip v := by
  rw [starRay,StarGraph.line_zero,starTip]

@[simp] theorem starRay_one (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) :
    D.starRay v x h 1 = x := by
  rw [starRay,StarGraph.line_one,D.e.apply_symm_apply]

theorem continuous_starRay (v : D.V) {Y : Type*} [TopologicalSpace Y]
    {x : Y → H.B.X} {t : Y → I} (cx : Continuous x) (ct : Continuous t)
    (h : ∀ y, x y ∈ D.closedStar v) :
    Continuous (fun y => D.starRay v (x y) (h y) (t y)) := by
  exact D.e.continuous.comp (StarGraph.continuous_line
    (continuous_const (y := D.tip v)) (D.e.symm.continuous.comp cx) ct
    (fun y => D.tip_face v _ (h y)))

theorem starRay_continuous (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) :
    Continuous (D.starRay v x h) :=
  D.continuous_starRay v (continuous_const (y := x)) continuous_id (fun _ => h)

theorem starRay_projection
    (v : D.V) (x : H.B.X) (h : x ∈ D.closedStar v) (t : I) :
    P.e (H.r.q (D.starRay v x h t)) =
      (1 - t.val) • P.e (H.r.q (D.starTip v)) + t.val • P.e (H.r.q x) := by
  obtain ⟨w,aff⟩ := D.project_cells
  change ∀ p, P.e (H.r.q (D.e p)) = Position.affine w p at aff
  rw [starRay,aff,Position.affine_line,← aff,← aff,D.e.apply_symm_apply,starTip]

theorem closedStar_inj (v : D.V) :
    InjOn (P.e ∘ H.r.q) (D.closedStar v) := by
  intro x hx y hy eq
  have loc : IsLocallyInjective (P.e ∘ H.r.q) :=
    (H.L.locally_injective H.last.full H.last.tracks H.r).comp_left P.emb.injective
  change P.e (H.r.q x) = P.e (H.r.q y) at eq
  have endpoint := Position.local_unique loc (D.starRay_continuous v x hx)
    (D.starRay_continuous v y hy)
    (by
      intro t
      change P.e (H.r.q (D.starRay v x hx t)) = P.e (H.r.q (D.starRay v y hy t))
      rw [D.starRay_projection,D.starRay_projection,eq]) (by simp)
  simpa only [starRay_one] using endpoint

variable (v : D.V)

def opposite : Set H.B.X := D.closedStar v \ D.star v

theorem opposite_zero (u : ↥(D.opposite v)) : (D.e.symm u.val).val v = 0 := by
  by_contra n
  exact u.property.2 ((D.in_star_iff u.val v).mpr n)

theorem starRay_height (u : ↥(D.opposite v)) (t : I) :
    (D.e.symm (D.starRay v u.val u.property.1 t)).val v = 1 - t.val := by
  simp [starRay_coord,D.opposite_zero v u]

theorem starRay_in_star (u : ↥(D.opposite v)) (t : I) :
    D.starRay v u.val u.property.1 t ∈ D.star v ↔ t.val < 1 := by
  change 0 < (D.e.symm _).val v ↔ _
  rw [D.starRay_height,sub_pos]

end
end WeakSakuma.Presentation.Rise.Triangulation
end
