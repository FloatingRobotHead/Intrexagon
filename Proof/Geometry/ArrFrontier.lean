module
public import Arrangement

@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Topology Function Filter
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

theorem interior_star {x y : R3} (inside : y ∈ interior A.region)
    (sub : A.label x ⊆ A.label y) : x ∈ A.region := by
  let f := fun t : ℝ => (1-t) • y + t • x
  have c : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ A.region :=
    c.continuousWithinAt (mem_interior_iff_mem_nhds.mp (by simpa [f] using inside))
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,h,lo,hi⟩ := (near.and (pos.and small)).exists
  have ge := A.sub_iff.mp sub
  have eq (j) : (A.test j).eval (f t) =
      (1-t)*(A.test j).eval y + t*(A.test j).eval x :=
    (A.test j).eval_mix _ _ (by ring)
  apply A.saturated _ h
  · intro j p
    rw [eq] at p
    by_contra! n
    have q := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi.le) (ge.2 j n.le)
    exact (add_neg_of_nonpos_of_neg q (mul_neg_of_pos_of_neg lo n)).not_ge p
  intro j p
  rw [eq] at p
  by_contra! n
  have q := mul_nonneg (sub_nonneg.mpr hi.le) (ge.1 j n.le)
  exact (add_pos_of_nonneg_of_pos q (mul_pos lo n)).not_ge p

theorem interior_of_sub {x y : R3} (inside : y ∈ interior A.region)
    (sub : A.label x ⊆ A.label y) : x ∈ interior A.region :=
  mem_interior_iff_mem_nhds.mpr ((A.labels_near x).mono
    (fun _ h => A.interior_star inside (h.trans sub)))

theorem boundary_faces (x y : ↥A.K.points)
    (hx : A.point x.val ∉ interior A.region)
    (sub : ∀ i, x.val i = 0 → y.val i = 0) :
    A.point y.val ∉ interior A.region := by
  have sat : ∀ x ∈ (interior A.region)ᶜ, ∀ y, A.label x ⊆ A.label y → y ∈ (interior A.region)ᶜ :=
    fun _ n _ h b => n (A.interior_of_sub b h)
  exact (A.point_marked_iff sat y.property).mpr fun j hj =>
    (A.point_marked_iff sat x.property).mp hx j (mt (sub j) hj)

end
end WeakSakuma.FiniteCells
end
