module

public import Intrexagon.PolyBranch
public import Intrexagon.PLLimit
public import Intrexagon.SidePlane

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
noncomputable section
abbrev Piece := R3 →ᵃ[ℝ] R3
abbrev Test := R3 →ᵃ[ℝ] ℝ
variable {x y z v : R3} {U V : Set R3} {L M : Test} {T : Set Test} {f g : R3 → R3} {r t : ℝ}

theorem ext_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : R3 →ᵃ[ℝ] E} (e : ⇑a =ᶠ[𝓝 x] ⇑b) : a = b := by
  apply AffineMap.ext
  intro y
  have c := (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] R3).continuous_of_finiteDimensional
  have d := c.tendsto 0
  rw [AffineMap.lineMap_apply_zero] at d
  obtain ⟨t,p,h⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually (d.eventually e)).exists
  change a (AffineMap.lineMap x y t) = b (AffineMap.lineMap x y t) at h
  rw [a.apply_lineMap,b.apply_lineMap,AffineMap.lineMap_apply_module,
    AffineMap.lineMap_apply_module,e.eq_of_nhds] at h
  exact (smul_right_inj p.ne').mp (add_left_cancel h)

theorem generic (fin : T.Finite) (o : IsOpen U) (m : U.Nonempty) :
    ∃ x ∈ U, ∀ L ∈ T, L x = 0 → L = 0 := by
  induction T,fin using Set.Finite.induction_on generalizing U with
  | empty => exact m.imp fun _ h => ⟨h,by simp⟩
  | @insert L S _ _ ih =>
    by_cases l : L = 0
    · obtain ⟨x,h,n⟩ := ih o m
      exact ⟨x,h,fun M i t => i.elim (fun e => e.trans l) (fun j => n M j t)⟩
    have k : (U ∩ {x | L x ≠ 0}).Nonempty := by
      by_contra h
      obtain ⟨x,u⟩ := m
      apply l
      apply ext_near (x := x)
      filter_upwards [o.mem_nhds u] with y j
      exact show L y = 0 from by_contra fun n => h ⟨y,j,n⟩
    obtain ⟨x,⟨h,b⟩,n⟩ := ih (o.inter (isOpen_ne_fun L.continuous_of_finiteDimensional
      continuous_const)) k
    exact ⟨x,h,fun M i t => n M (i.resolve_left (fun e => b (e ▸ t))) t⟩

def cross (x : R3) (L M : Test) : Test := L x • M - M x • L

def Clean (T : Set Test) (z : R3) : Prop :=
  ∃ L : Test, L ≠ 0 ∧ L z = 0 ∧ ∀ M ∈ T, M z = 0 → M ≠ 0 → ∀ v, M v = 0 → L v = 0

theorem clean_segment (fin : T.Finite) (o : IsOpen U) (m : U.Nonempty)
    (p : IsOpen V) (n : V.Nonempty) :
    ∃ x ∈ U, ∃ y ∈ V, ∀ z ∈ segment ℝ x y, Clean T z := by
  obtain ⟨x,h,g⟩ := generic fin o m
  obtain ⟨y,k,q⟩ := generic (fin.image2 (cross x) fin) p n
  refine ⟨x,h,y,k,?_⟩
  intro z j
  by_cases r : ∃ L ∈ T, L z = 0 ∧ L ≠ 0
  · obtain ⟨L,a,b,c⟩ := r
    refine ⟨L,c,b,fun M d e i v w => ?_⟩
    have f : cross x L M = 0 := by
      apply q _ (mem_image2.mpr ⟨L,a,M,d,rfl⟩)
      rw [segment_eq_image_lineMap] at j
      obtain ⟨t,_,rfl⟩ := j
      have nz : t ≠ 0 := by
        rintro rfl
        rw [AffineMap.lineMap_apply_zero] at b
        exact c (g _ a b)
      rw [L.apply_lineMap,AffineMap.lineMap_apply_ring] at b
      rw [M.apply_lineMap,AffineMap.lineMap_apply_ring] at e
      change L x * M y - M x * L y = 0
      apply (mul_eq_zero.mp (show t * (L x * M y - M x * L y) = 0 by
        linear_combination L x * e - M x * b)).resolve_left nz
    have l : L x * M v - M x * L v = 0 := congrArg (fun J : Test => J v) f
    rw [w,mul_zero,zero_sub,neg_eq_zero] at l
    exact (mul_eq_zero.mp l).resolve_left (fun t => i (g _ d t))
  let L : Test := AffineMap.fst - AffineMap.const ℝ _ z.1
  refine ⟨L,?_,sub_self _,fun M a b c => (r ⟨M,a,b,c⟩).elim⟩
  intro h
  have : z.1+1-z.1 = 0 := congrArg (fun J : Test => J (z.1+1,0)) h
  linarith

end
end Tame.Orientation

end
