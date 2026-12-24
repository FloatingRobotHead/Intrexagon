module

public import Intrexagon.TransPosition
public import CycleRealize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Edges
open Set Function Filter Topology Metric WeakSakuma NormedSpace Poly Transverse
noncomputable section
variable {K : Set R3} {x y z u v a b p : R3}

def ray (x y : R3) := Poly.dir (y-x)
def ways (K : Set R3) (x : R3) := {u | ∃ y ≠ x, segment ℝ x y ⊆ K ∧ ray x y = u}

theorem ray_point (h : x ∈ segment ℝ a b) (n : x ≠ a) :
    ∃ t ∈ Ioc (0:ℝ) 1, x = a + t • (b-a) := by
  rw [segment_eq_image'] at h
  obtain ⟨t,⟨m,k⟩,rfl⟩ := h
  exact ⟨t,⟨m.lt_of_ne (by intro e; simp [← e] at n),k⟩,rfl⟩

theorem ray_eq (h : x ∈ segment ℝ a b) (n : x ≠ a) : ray a x = ray a b := by
  obtain ⟨t,m,rfl⟩ := ray_point h n
  rw [ray,add_sub_cancel_left,Poly.dir,normalize_smul_of_pos m.1]
  rfl

theorem ray_opp (a b : R3) : ray b a = -ray a b := by
  rw [ray,← neg_sub,Poly.dir,normalize_neg]
  rfl

theorem ray_back (h : x ∈ segment ℝ a b) (n : x ≠ a) : ray x a = ray b a := by
  rw [ray_opp,ray_eq h n,ray_opp a b]

theorem ray_distinct (k : x ∈ segment ℝ a b) (m : x ≠ a) (n : x ≠ b) :
    ray x a ≠ ray x b := by
  rw [ray_back k m,ray_back (show x ∈ segment ℝ b a by rwa [segment_symm]) n,ray_opp a b]
  intro e
  have z := neg_eq_self.mp e
  have j : b-a = 0 := (normalize_eq_zero_iff _).mp z
  rw [sub_eq_zero.mp j,segment_same,mem_singleton_iff] at k
  exact m k

theorem closer (n : y ≠ x) (h : ray x y = ray x z) (l : ‖y-x‖ < ‖z-x‖) :
    y ∈ openSegment ℝ x z := by
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr n)
  have q := p.trans l
  rw [openSegment_eq_image']
  refine ⟨‖y-x‖ / ‖z-x‖,⟨div_pos p q,(div_lt_one q).mpr l⟩,?_⟩
  dsimp only
  rw [div_eq_mul_inv,mul_smul]
  change x + ‖y-x‖ • ray x z = _
  rw [← h,ray,Poly.dir,norm_smul_normalize,add_sub_cancel]

theorem same_endpoint (a : y ≠ x) (b : z ≠ x) (h : ray x y = ray x z)
    (m : y ∉ openSegment ℝ x z) (n : z ∉ openSegment ℝ x y) : y = z := by
  rcases lt_trichotomy ‖y-x‖ ‖z-x‖ with t|t|t
  · exact (m (closer a h t)).elim
  · have w := congrArg (fun v : R3 => ‖y-x‖ • v) h
    change ‖y-x‖ • NormedSpace.normalize (y-x) = ‖y-x‖ • NormedSpace.normalize (z-x) at w
    rw [norm_smul_normalize,t,norm_smul_normalize] at w
    exact sub_left_inj.mp w
  exact (n (closer b h.symm t)).elim

theorem initial (h : x ∈ segment ℝ a b) (n : x ≠ a) :
    openSegment ℝ x a ⊆ openSegment ℝ a b := by
  obtain ⟨t,m,rfl⟩ := ray_point h n
  rw [openSegment_symm,openSegment_eq_image',openSegment_eq_image']
  rintro _ ⟨s,k,rfl⟩
  refine ⟨s*t,⟨mul_pos k.1 m.1,(mul_le_of_le_one_right k.1.le m.2).trans_lt k.2⟩,?_⟩
  dsimp only
  rw [add_sub_cancel_left,smul_smul]

theorem point_near (h : y ≠ x) {U : Set R3} (k : U ∈ 𝓝 x) :
    ∃ z ∈ segment ℝ x y, z ∈ U ∧ z ≠ x := by
  have c : Continuous (fun s : ℝ => x + s • (y-x)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨s,t,a,m⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually
    ((eventually_lt_nhds one_pos).and ((c.tendsto 0).eventually (show U ∈ 𝓝 (x + (0:ℝ) • (y-x)) by simpa)))).exists
  rw [segment_eq_image']
  exact ⟨_,⟨s,⟨t.le,a.le⟩,rfl⟩,m,by simpa using (smul_ne_zero t.ne' (sub_ne_zero.mpr h))⟩

end
end Tame.Edges

end
