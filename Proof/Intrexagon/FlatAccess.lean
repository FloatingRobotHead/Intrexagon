module

public import Intrexagon.RemoteFree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

variable {J : Camera} {K : Knot} {p t i j x z y : ℝ} {V W : Set ℝ}

theorem site_eq (m : AtPlane J K p i x z) : planeSites J K p i = (x,z) := by
  have e := (eq_inv_of_mul_eq_one_left m.denom).symm
  simp only [planeSites,e,m.horiz]

theorem site_pos (m : AtPlane J K p i x z) : ∀ᶠ u in 𝓝 i, 0 < J.L (ray K p u) :=
  ((J.L.continuous.comp (K.continuous.sub (continuous_const (y := K.curve p)))).tendsto
      i).eventually (lt_mem_nhds (positive m))

theorem Free.cover (f : Free J K p i x z) (m : AtPlane J K p i x z)
    (flat : ∀ᶠ u in 𝓝 i, signal J K p u = 0)
    (hh : V ∈ 𝓝 i) (hw : W ∈ 𝓝 z) :
    ∀ᶠ v in 𝓝 x, ∃ u ∈ V, ∃ y ∈ W, AtPlane J K p u v y := by
  have alt : ∀ᶠ u in 𝓝 i, (planeSites J K p u).2 ∈ W := ((continuous_snd.tendsto (x,z)).comp (lim_planeSites m)) hw
  have win : ∀ᶠ u in 𝓝 i, u ∈ V ∧ signal J K p u = 0 ∧
      0 < J.L (ray K p u) ∧ (planeSites J K p u).2 ∈ W :=
    (eventually_mem_set.mpr hh).and (flat.and ((site_pos m).and alt))
  obtain ⟨a,b,hi,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp win
  have mv := f _ (isOpen_Ioo.mem_nhds hi)
  obtain ⟨w,⟨u,hu,on⟩,lt⟩ := mv.1.exists
  obtain ⟨r,⟨v,hv,en⟩,gt⟩ := mv.2.exists
  let X i := (planeSites J K p i).1
  have cr : Continuous (ray K p) := K.continuous.sub continuous_const
  have c : ContinuousOn X (Ioo a b) := by
    exact ((J.L.continuous.comp cr).continuousOn.inv₀
      (fun i k => (sub k).2.2.1.ne')).mul (J.X.continuous.comp cr).continuousOn
  have lo : X u < x := by unfold X; rw [site_eq on]; exact lt
  have high : x < X v := by unfold X; rw [site_eq en]; exact gt
  filter_upwards [Icc_mem_nhds lo high] with s hs
  obtain ⟨q,hq,eq⟩ := isPreconnected_Ioo.intermediate_value hu hv c hs
  obtain ⟨qv,qz,qp,qw⟩ := sub hq
  exact ⟨q,qv,_,qw,eq ▸ site qz qp⟩

theorem Free.unframe (f : Free (reframe J 1 x) K p i (change x 1 x) z) :
    Free J K p i x z := by
  intro W w
  let g : Pt → Pt := fun u => (u.1+x,u.2)
  have cg : Continuous g := (continuous_fst.add continuous_const).prodMk continuous_snd
  have eq : g (change x 1 x,z) = (x,z) := by simp [change,g]
  have mono (v : Pt) (on : v ∈ sites (reframe J 1 x) K p W) : g v ∈ sites J K p W := by
    obtain ⟨u,h,m⟩ := on
    refine ⟨u,h,m.height,m.denom,?_,m.level⟩
    have de : v.2 * J.L (ray K p u) = 1 := m.denom
    have hz := m.horiz
    simp [reframe,mul_sub] at hz
    rw [mul_left_comm v.2 x,de,mul_one] at hz
    change v.2 * J.X (ray K p u) = v.1 + x
    linarith
  have near : Tendsto g (𝓝 (change x 1 x,z)) (𝓝 (x,z)) := eq ▸ cg.tendsto _
  constructor
  · apply near.frequently
    apply (f W w).1.mono
    exact fun v h => ⟨mono v h.1,by simpa [g,change] using h.2⟩
  apply near.frequently
  apply (f W w).2.mono
  exact fun v h => ⟨mono v h.1,by simpa [g,change] using h.2⟩

theorem NoTies.free_here (r : NoTies J K p t) (m : AtPlane J K p i x z)
    (n : AtPlane J K p j x y) (ne : z ≠ y) (pin : i ∈ pins (signal J K p) t) :
    Free J K p j x y := (r.free m n ne pin one_ne_zero).unframe

theorem NoTies.one_here (r : NoTies J K p t) (m : AtPlane J K p i x z)
    (n : AtPlane J K p j x y) (ne : z ≠ y) : Free J K p i x z ∨ Free J K p j x y :=
  (r.one m n ne one_ne_zero).imp Free.unframe Free.unframe

end
end Tame.Level

end
