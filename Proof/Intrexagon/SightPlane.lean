module

public import Intrexagon.SightTriple
public import Intrexagon.SteadyFace
public import Intrexagon.Rerun

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Chord Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p h e x q : ℝ} {H : Set Pt} {A B t y : Pt}
  {φ : Pt →L[ℝ] ℝ} {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y}

def faceRow (J : Camera) (φ : Pt →L[ℝ] ℝ) (t : Pt) :=
  φ.comp (J.X.prod J.Y) - φ t • J.L

theorem on_face (a : front J K p h) (v : φ (proj J K p h) = φ t) :
    faceRow J φ t (ray K p h) = 0 := by
  have e : proj J K p h = alt J K p h • (J.X (ray K p h),J.Y (ray K p h)) := rfl
  rw [e,map_smul,smul_eq_mul] at v
  simp only [faceRow,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    smul_apply,smul_eq_mul,← v,alt]
  field_simp [ne_of_gt a]
  ring

def Constrained (J : Camera) (P : Y → Space) :=
  ∀ (q : Y) (a b c : ℝ),
    (∀ᶠ i in 𝓝 q, a * J.X (P i - P q) + b * J.Y (P i - P q) - c * J.L (P i - P q) = 0) →
      a = 0 ∧ c = 0

theorem constrained_flat (f : Faithful J) {P : Y → Space} (l : EscapesLines P)
    (flat : ∀ i j, J.Y (P i - P j) = 0) : Constrained J P := by
  intro q a b c e
  by_contra! z
  have ne : a ≠ 0 ∨ c ≠ 0 := or_iff_not_imp_left.mpr fun n => z (not_not.mp n)
  obtain ⟨n,k⟩ := axis_direction f (m := -a) (d := c) (ne.imp_left neg_ne_zero.mpr)
  apply l.not_axis q n
  filter_upwards [e] with i h
  have y := flat i q
  apply k _ y
  simp only [normal,sub_apply,smul_apply,smul_eq_mul,y] at h ⊢
  linarith

theorem fixed_beams {R : Y → ThreeTimes → Prop} {w : ThreeTimes} {V : Set ThreeTimes}
    (c : Continuous ξ) (avoid : Constrained J (K.curve ∘ ξ))
    (rt : Generic.Retest R r) (yes : R r w) (W : V ∈ 𝓝 w)
    (s : SupportsAt H t φ) (n : (interior H).Nonempty) (ord : t.2 ≠ 0)
    (sub : ∀ i u, u ∈ V → R i u → OnBeam K (ξ i) u ∧
      front J K p u.1 ∧ front J K p u.2.2 ∧
      φ (proj J K p u.1) = φ t ∧ φ (proj J K p u.2.2) = φ t) : False := by
  let F := faceRow J φ t
  let P := K.curve ∘ ξ
  have cp : Continuous P := K.continuous.comp c
  have edge : ∀ᶠ i in 𝓝 r, F (P i) = F (K.curve p) := by
    apply rt w yes V W {i | F (P i) = F (K.curve p)}
      (isClosed_eq (F.continuous.comp cp) continuous_const)
    intro i u m h
    obtain ⟨b,a,d,y,z⟩ := sub i u m h
    obtain ⟨j,k,rp⟩ := b.spine p
    change F (K.curve (ξ i)) = _
    apply sub_eq_zero.mp
    rw [← map_sub]
    change faceRow J φ t (ray K p (ξ i)) = _
    rw [rp,map_add,map_smul,map_smul,on_face a y,on_face d z,smul_zero,smul_zero,add_zero]
  let a := φ (1,0)
  have coeff (w : Pt) : φ w = w.1*a + w.2*φ (0,1) := by
    have v : w.1 • ((1,0) : Pt) + w.2 • ((0,1) : Pt) = w := by ext <;> simp
    simpa only [map_add,map_smul,smul_eq_mul,a] using (congrArg φ v).symm
  obtain ⟨ha,ht⟩ := avoid r a (φ (0,1)) (φ t) (by
    filter_upwards [edge] with i hi
    have hz : F (P i - P r) = 0 := by
      rw [map_sub,hi,edge.self_of_nhds,sub_self]
    simp only [F,faceRow,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      smul_apply,smul_eq_mul] at hz
    rw [coeff] at hz
    change a * J.X (P i-P r) + φ (0,1) * J.Y (P i-P r) - φ t * J.L (P i-P r) = 0
    simpa only [mul_comm] using hz)
  have y := coeff t
  rw [ha,mul_zero,zero_add,ht] at y
  have y0 := (mul_eq_zero.mp y.symm).resolve_left ord
  obtain ⟨z,mz⟩ := n
  have bad := s.lt z mz
  rw [coeff z,ht,ha,y0,mul_zero,mul_zero,add_zero] at bad
  exact lt_irrefl _ bad

end
end Tame.Graph

end
