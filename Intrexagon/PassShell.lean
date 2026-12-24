module

public import Intrexagon.PassImage
public import Intrexagon.ExactBox

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Set Function Filter Topology Metric WeakSakuma Sides Cut Turn
noncomputable section
variable {K : Knot} {G H J : Space ≃ₜ R3} {S : Set Space} {a b t : ℝ}

abbrev Links (K : Knot) (H : Space ≃ₜ R3) (S : Set Space) (a b : ℝ) :=
  Through (H '' range K.curve) (H '' S) (H (K.curve a)) (H (K.curve b))

theorem Links.rechart (p : Links K H S a b) (q : Poly.Round (J '' S)) :
    Links K J S a b := by
  let E := H.symm.trans J
  have id (z : Space) : E (H z) = J z := by simp only [E,Homeomorph.trans_apply,H.symm_apply_apply]
  have im (X : Set Space) : E '' (H '' X) = J '' X := by rw [image_image]; exact image_congr fun z _ => id z
  simpa only [im,id] using Through.image p E (by rwa [im])

theorem Links.agree (p : Links K H S a b) (q : EqOn J H S) :
    Links K J S a b := Links.rechart p (by rw [q.image_eq]; exact p.round)

theorem Links.compact (p : Links K H S a b) : IsCompact S := by
  simpa using (p.round.compact.image H.symm.continuous)

theorem Links.hit (p : Links K H S a b) {z : Space} (m : z ∈ S) (n : z ∈ range K.curve) :
    z = K.curve a ∨ z = K.curve b :=
  (p.only _ (mem_image_of_mem H m) (mem_image_of_mem H n)).imp (fun e => H.injective e) (fun e => H.injective e)

theorem Links.first (p : Links K H S a b) : K.curve a ∈ S :=
  (H.injective.mem_set_image).mp (Through.first p).sheet

theorem Links.last (p : Links K H S a b) : K.curve b ∈ S := Links.first (Through.symm p)

theorem arc_ends {P : R3 → Prop} (i : a < b) (h : ∀ t ∈ Ioo a b, P (G (K.curve t))) :
    (∃ᶠ y in 𝓝 (G (K.curve a)), y ∈ G '' range K.curve ∧ P y) ∧
    (∃ᶠ y in 𝓝 (G (K.curve b)), y ∈ G '' range K.curve ∧ P y) := by
  have c (x) : Tendsto (fun t => G (K.curve t)) (𝓝 x) (𝓝 (G (K.curve x))) :=
    (G.continuous.comp K.continuous).tendsto _
  exact ⟨(c _).frequently (((frequently_gt_nhds _).and_eventually (gt_mem_nhds i)).mono
    (fun t e => ⟨mem_image_of_mem G (mem_range_self t),h t e⟩)),
    (c _).frequently (((frequently_lt_nhds _).and_eventually (lt_mem_nhds i)).mono
    (fun t e => ⟨mem_image_of_mem G (mem_range_self t),h t ⟨e.2,e.1⟩⟩))⟩

theorem Shell.through (p : Shell K G a b) :
    Through (G '' range K.curve) Poly.cube (G (K.curve a)) (G (K.curve b)) := by
  let f (x : R3) := Sides.dir (‖x‖ - 1)
  have h := arc_ends (K := K) (G := G) (P := fun x => f x = -1) p.lt (fun t m =>
    dir_neg (sub_neg.mpr ((p.sides t ⟨m.1.le,m.2.trans p.short⟩).1.mpr m)))
  have j := arc_ends (K := K) (G := G) (P := fun x => f x = 1) p.short (fun t m =>
    dir_pos (sub_pos.mpr (lt_of_not_ge (mt
      (p.sides t ⟨(p.lt.trans m.1).le,m.2⟩).2.mp m.1.not_ge))))
  rw [K.periodic a] at j
  have q {x} (m : x ∈ range K.curve) : G x ∈ Poly.cube ↔ x ∈ marks K a b :=
    Poly.cube_iff.trans (p.rim m)
  refine ⟨Poly.cube_round,G.injective.ne (Ray.knot_distinct K p.lt p.short),
    ⟨mem_image_of_mem G (mem_range_self _),(q (mem_range_self _)).mpr (Or.inl rfl),
      f,Eventually.of_forall norm_sign,j.2,h.1⟩,
    ⟨mem_image_of_mem G (mem_range_self _),(q (mem_range_self _)).mpr (Or.inr rfl),
      f,Eventually.of_forall norm_sign,j.1,h.2⟩,?_⟩
  rintro _ n ⟨x,m,rfl⟩
  exact Or.imp (congrArg G) (congrArg G) ((q m).mp n)

def skin (G : Space ≃ₜ R3) : Set Space := G ⁻¹' Poly.cube

theorem Shell.links (p : Shell K G a b) : Links K G (skin G) a b := by
  unfold Links skin
  rw [image_preimage_eq _ G.surjective]
  exact p.through

end
end Tame.View

end
