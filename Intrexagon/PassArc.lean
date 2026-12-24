module

public import Intrexagon.PassShell

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Set Function Filter Topology Metric WeakSakuma Sides Cut Turn
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S T W : Set Space} {a b u v t l r : ℝ}

theorem cyclic (K : Knot) (H : Space ≃ₜ R3) : Cyclic (H '' range K.curve) := by
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  have eq : H '' range K.curve \ {H (K.curve t)} = (H ∘ K.curve) '' Ioo t (t+1) := by
    ext x
    constructor
    · rintro ⟨⟨_,⟨u,rfl⟩,rfl⟩,n⟩
      obtain ⟨s,d,e⟩ := represent K t u
      refine ⟨s,⟨d.1.lt_of_ne ?_,d.2⟩,congrArg H e⟩
      rintro rfl
      exact n (congrArg H e.symm)
    rintro ⟨u,h,rfl⟩
    exact ⟨mem_image_of_mem H (mem_range_self u),(H.injective.ne (Ray.knot_distinct K h.1 h.2)).symm⟩
  rw [eq]
  exact isPreconnected_Ioo.image _ (H.continuous.comp K.continuous).continuousOn

theorem Links.avoid (p : Links K H S a b) (i : a < t) (j : t < a+1) (n : t ≠ b)
    (l : a < b) (s : b < a+1) : K.curve t ∉ S := by
  intro m
  rcases Links.hit p m (mem_range_self _) with e|e
  · exact Ray.knot_distinct K i j e.symm
  exact n (self_inj K a ⟨i,j⟩ ⟨l,s⟩ e)

theorem Links.ordered (p : Links K H S a b) (i : a < u) (j : u < b) (k : b < v)
    (l : v < a+1) {f : R3 → ℝ} (h : ∀ x, Signed (H '' S) f x) :
    f (H (K.curve u)) ≠ f (H (K.curve v)) := by
  have m (t : ℝ) (z : t ∈ Ioo a (a+1)) (n : t ≠ b) : H (K.curve t) ∉ H '' S :=
    mt H.injective.mem_set_image.mp (Links.avoid p z.1 z.2 n (i.trans j) (k.trans l))
  have g (x y : ℝ) (d : Ioo x y ⊆ Ioo a (a+1)) (n : b ∉ Ioo x y)
      (a' b' : ℝ) (r : a' ∈ Ioo x y) (s : b' ∈ Ioo x y) :
      f (H (K.curve a')) = f (H (K.curve b')) := by
    apply constant_away h (isPreconnected_Ioo.image (H ∘ K.curve)
      (H.continuous.comp K.continuous).continuousOn) _ ⟨_,r,rfl⟩ ⟨_,s,rfl⟩
    rw [disjoint_left]
    rintro _ ⟨t,q,rfl⟩
    exact m t (d q) (fun e => n (e ▸ q))
  intro eq
  have all (x) (hx : x ∈ H '' range K.curve) (nz : f x ≠ 0) :
      f x = f (H (K.curve u)) := by
    obtain ⟨_,⟨t,rfl⟩,rfl⟩ := hx
    obtain ⟨w,d,e⟩ := represent K a t
    rw [← e] at nz ⊢
    rcases d.1.eq_or_lt with rfl|a0
    · exact (nz ((h _).1 (Through.first p).sheet).1).elim
    rcases lt_trichotomy w b with a1|e|a1
    · exact g a b (Ioo_subset_Ioo le_rfl (k.trans l).le) right_notMem_Ioo w u ⟨a0,a1⟩ ⟨i,j⟩
    · rw [e] at nz
      exact (nz ((h _).1 (Through.last p).sheet).1).elim
    exact (g b (a+1) (Ioo_subset_Ioo (i.trans j).le le_rfl) left_notMem_Ioo w v ⟨a1,d.2⟩
      ⟨k,l⟩).trans eq.symm
  obtain ⟨a0,b0⟩ := (Through.first p).signs p.round h
  obtain ⟨x,s,t⟩ := a0.exists
  obtain ⟨y,w,z⟩ := b0.exists
  have hx := all x s (t ▸ one_ne_zero)
  have hy := all y w (z ▸ neg_ne_zero.mpr one_ne_zero)
  exact (neg_lt_self zero_lt_one).ne (z.symm.trans (hy.trans (hx.symm.trans t)))

theorem Links.interlace (p : Links K H S a b) (q : Links K H T u v)
    (i : a < u) (j : u < b) (k : b < v) (l : v < a+1) :
    Disjoint (H '' S ∩ H '' T) (H '' range K.curve) ∧
      Apart (H '' S) (H (K.curve u)) (H (K.curve v)) := by
  obtain ⟨f,h⟩ := (p.round.flat.separating p.round.compact.isClosed).global
  refine ⟨?_, f,h,Links.ordered p i j k l h⟩
  rw [inter_comm]
  exact q.missing
    (mt H.injective.mem_set_image.mp (Links.avoid p i (j.trans (k.trans l)) j.ne (i.trans j) (k.trans l)))
    (mt H.injective.mem_set_image.mp (Links.avoid p ((i.trans j).trans k) l k.ne' (i.trans j) (k.trans l)))

theorem Links.merge (p : Links K H S a b) (q : Links K H T u v)
    (i : a < u) (j : u < b) (k : b < v) (l : v < a+1)
    (o : IsOpen W) (s : S ⊆ W) (d : T ⊆ W) :
    ∃ B ⊆ W, Links K H B a v := by
  obtain ⟨m,n⟩ := Links.interlace p q i j k l
  obtain ⟨B,w,y,_⟩ := Cut.merge (cyclic K H) ((Ray.knot_compact K).image H.continuous).isClosed
    p q m n (H.isOpenMap _ o) (image_mono s) (image_mono d)
  exact ⟨H ⁻¹' B,fun _ e => H.injective.mem_set_image.mp (y e),
    by unfold Links; rwa [image_preimage_eq _ H.surjective]⟩

end
end Tame.View

end
