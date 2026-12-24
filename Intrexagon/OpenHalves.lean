module

public import Intrexagon.ArcRays

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Turn Stack PL
noncomputable section

def LowerBy (k f : ℝ → Strip) (D : Set ℝ) :=
  ∃ r : Z → ℝ, Continuous r ∧ ∀ i ∈ D, f i = ((k i).1 - r (k i).2,(k i).2)

structure OpenHalves (f : ℝ → Strip) (L t R : ℝ) : Prop where
  below : ∀ i ∈ Ico L t, (f i).1 < 0
  zero : (f t).1 = 0
  above : ∀ j ∈ Ioc t R, 0 < (f j).1

variable {k f g : ℝ → Strip} {L t R : ℝ} {D : Set ℝ} {i : ℝ}

theorem LowerBy.fixed (h : LowerBy k f D) (m : i ∈ D) : (f i).2 = (k i).2 := by
  obtain ⟨r,_,e⟩ := h
  rw [e i m]

theorem LowerBy.before (h : LowerBy k f D) (mi : i ∈ D) {j} (mj : j ∈ D)
    (same : (k i).2 = (k j).2) : (f i).1 < (f j).1 ↔ (k i).1 < (k j).1 := by
  obtain ⟨r,_,e⟩ := h
  rw [e i mi,e j mj]
  simp only [same,sub_lt_sub_iff_right]

theorem LowerBy.of_eq (h : LowerBy k f D) (e : EqOn k g D) : LowerBy g f D := by
  obtain ⟨r,c,a⟩ := h
  exact ⟨r,c,fun i m => by rw [← e m]; exact a i m⟩

theorem Track.split (h : Track k L t R)
    (o : OrderedAt (k '' Icc L t) (k '' Icc t R) (k t).2)
    (m : Misses k L t R) :
    ∃ G : Strip ≃ₜ Strip, Made G ∧ OpenHalves (G ∘ k) L t R ∧
      LowerBy k (G ∘ k) (Icc L t) ∧ LowerBy k (G ∘ k) (Icc t R) := by
  let A := k '' Icc L t
  let B := k '' Icc t R
  have ca : IsCompact A := isCompact_Icc.image_of_continuousOn (h.cont.mono h.left)
  have cb : IsCompact B := isCompact_Icc.image_of_continuousOn (h.cont.mono h.right)
  have at' : k t ∈ A := mem_image_of_mem k (right_mem_Icc.mpr h.lt.le)
  have bt : k t ∈ B := mem_image_of_mem k (left_mem_Icc.mpr h.tr.le)
  obtain ⟨G,d,ag,b,a,u⟩ := separate_halves ca cb h.meet o (h.noRay o m)
  have gt : k t ∈ G '' A := ⟨_,at',b _ bt⟩
  obtain ⟨r,cr,s⟩ := Stack.pair (ca.image G.continuous) cb ⟨_,gt⟩ ⟨_,bt⟩ u
  obtain ⟨H,ah,w⟩ := Stack.fiber_map (fun _ => 1) (-r) continuous_const cr.neg (fun _ => one_pos)
  have step (x : Strip) : H x = (x.1 - r x.2,x.2) := by rw [w,one_mul,Pi.neg_apply,sub_eq_add_neg]
  have left (i) (mi : i ∈ Ico L t) : G (k i) ∉ B := by
    rintro ⟨j,mj,e⟩
    have ij := h.inj (h.right mj) (h.left (Ico_subset_Icc_self mi)) (G.injective
      ((b _ (mem_image_of_mem k mj)).trans e))
    exact mi.2.not_ge (mj.1.trans_eq ij)
  have right (j) (mj : j ∈ Ioc t R) : k j ∉ G '' A := by
    rintro ⟨_,⟨i,mi,rfl⟩,e⟩
    have ij := h.inj (h.left mi) (h.right (Ioc_subset_Icc_self mj)) (G.injective
      (e.trans (b _ (mem_image_of_mem k (Ioc_subset_Icc_self mj))).symm))
    exact mj.1.not_ge (ij.symm.le.trans mi.2)
  refine ⟨G.trans H,ag.trans ah,⟨?_,?_,?_⟩,⟨d.v+r,d.cont.add cr,?_⟩,⟨r,cr,?_⟩⟩
  · intro i mi
    rw [Function.comp_apply,Homeomorph.trans_apply,step]
    exact sub_neg.mpr (s.lt_left (mem_image_of_mem G (mem_image_of_mem k
      (Ico_subset_Icc_self mi))) (left i mi))
  · rw [Function.comp_apply,Homeomorph.trans_apply,b _ bt,step]
    exact sub_eq_zero.mpr (s.touch gt bt).symm
  · intro j mj
    have mb : k j ∈ B := mem_image_of_mem k (Ioc_subset_Icc_self mj)
    rw [Function.comp_apply,Homeomorph.trans_apply,b _ mb,step]
    exact sub_pos.mpr (s.lt_right mb (right j mj))
  · intro i mi
    rw [Function.comp_apply,Homeomorph.trans_apply,step,a _ (mem_image_of_mem k mi)]
    simp only [Speed.fall,one_mul,Pi.add_apply,sub_add_eq_sub_sub]
  intro j mj
  rw [Function.comp_apply,Homeomorph.trans_apply,b _ (mem_image_of_mem k mj),step]

end
end Tame.Flow

end
