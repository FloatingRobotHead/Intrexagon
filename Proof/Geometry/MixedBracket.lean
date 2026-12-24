module

public import HitTargets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Filter Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ} {rev : Bool}

namespace Mixed
variable {P : Set Space} {E : PlaneEquation P} {s : ℝ}

def Access (K : Knot) {P : Set Space} (E : PlaneEquation P) (s : ℝ) (v : Space) : Prop :=
  ∃ t : ℝ, K.curve t = v ∧ ∃ᶠ x in 𝓝 t, 0 < s * (E.H (K.curve x) - E.d)

theorem access_curve {t : ℝ} :
    Access K E s (K.curve t) ↔ ∃ᶠ x in 𝓝 t, 0 < s * (E.H (K.curve x) - E.d) := by
  refine ⟨?_,fun h => ⟨t,rfl,h⟩⟩
  rintro ⟨u,he,freq⟩
  exact transfer_often (R := fun v => 0 < s * (E.H v - E.d)) he freq

theorem access_compact (K : Knot) (E : PlaneEquation P) (s : ℝ) :
    IsCompact {v | Access K E s v} := by
  have sub : {v | Access K E s v} ⊆ range K.curve := fun _ ⟨t,eq,_⟩ => ⟨t,eq⟩
  have eq : K.curve ⁻¹' {v | Access K E s v} =
      closure {x | 0 < s * (E.H (K.curve x) - E.d)} :=
    by
    ext t
    rw [mem_preimage,mem_setOf,access_curve,mem_closure_iff_frequently]
    rfl
  rw [← turn_image K sub 0,eq]
  exact (isCompact_Icc.inter_right isClosed_closure).image K.continuous

theorem active_iff_access {v : Space} (on : v ∈ P) (hit : v ∈ range K.curve) :
    v ∈ K.activeImage P ↔ Access K E 1 v ∨ Access K E (-1) v := by
  obtain ⟨t,rfl⟩ := hit
  have plane : P = {x | E.H x - E.d = 0} := by
    simpa only [sub_eq_zero] using E.plane
  rw [plane] at on
  have eq := K.curve_mem_activeImage_zero_iff (h := fun x => E.H x - E.d) (t := t) on
  rw [← plane] at eq
  simp only [access_curve,Displacement.upAt,Displacement.downAt,mem_closure_iff_frequently,
    Function.comp_apply,mem_setOf_eq,one_mul,neg_one_mul,neg_pos] at eq ⊢
  exact eq

theorem active_access (hp : IsClosed P) {v : Space} (h : v ∈ K.activeImage P) :
    Access K E 1 v ∨ Access K E (-1) v :=
  (active_iff_access (E := E) (K.activeImage_subset hp h) (image_subset_range _ _ h)).mp h

theorem inactive_movable {l : LineParam} {t : ℝ} (hp : IsClosed P)
    (on : K.curve t ∈ P) (inactive : K.curve t ∉ K.activeImage P)
    (good : through K l ∉ rationalLines K) :
    ∃ᶠ u in 𝓝 t, u ∈ interior (K.curve ⁻¹' P) ∧ K.curve u ∉ through K l := by
  exact mem_closure_iff_frequently.mp
    (ScaleArray.Cluster.off_line good (flat_of_inactive hp on inactive))

end Mixed

open Mixed
variable {E : PlaneEquation A.P}

namespace MixedEnds
variable (mix : MixedEnds A E rev) (no : ¬ Minor.HasCertificate K) (ready : A.Ready m)
include mix no ready

end MixedEnds
end
end Tame.Ray.Box

end
