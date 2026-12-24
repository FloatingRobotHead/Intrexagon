module

public import Intrexagon.DustPartition

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def Free (f : ℝ → Strip) (I : Set ℝ) (F : Set Strip) (u : Z) :=
  ∀ s ∈ visits f I u, f s ∉ F

variable {f : ℝ → Strip} {I : Set ℝ} {F : Set Strip} {O : Set Z} {s t : ℝ} {u : Z} {x : Strip}
variable {ι : Type} {B : ι → Set ℝ}

theorem visits_compact (k : IsCompact I) (c : ContinuousOn f I) (u : Z) :
    IsCompact (visits f I u) :=
  k.of_isClosed_subset (c.snd.preimage_isClosed_of_isClosed k.isClosed isClosed_singleton)
    (fun _ m => m.1)

theorem plateau {A V : Set ℝ} (c : IsClosed A) (o : IsOpen V) (h : A ⊆ V) :
    ∃ p : ℝ → ℝ, Continuous p ∧ (∀ x, p x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∉ V, p x = 0) ∧ ∀ x ∈ A, ∀ᶠ y in 𝓝 x, p y = 1 := by
  obtain ⟨B,b,a,d⟩ := normal_exists_closure_subset c o h
  obtain ⟨p,z,w,m⟩ := exists_continuous_zero_one_of_isClosed o.isClosed_compl isClosed_closure
    (disjoint_left.mpr (fun _ n y => n (d y)))
  refine ⟨p,p.continuous,m,fun _ y => z y,?_⟩
  intro x y
  filter_upwards [b.mem_nhds (a y)] with t k using w (subset_closure k)

theorem free_profile [Finite ι] (c : ContinuousOn f I) (j : InjOn f I)
    (cf : IsClosed F) (free : Free f I F u)
    (cp : ∀ i, IsCompact (B i)) (sub : ∀ i, B i ⊆ visits f I u)
    (dis : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∃ h : Profile ι, ∃ O ∈ 𝓝 u, (∀ x ∈ F, x.2 ∈ O → ∀ i, h.gate i x.1 = 0) ∧
      ∀ i, ∀ s ∈ B i, ∀ᶠ t in 𝓝[I] s, h.gate i (f t).1 = 1 := by
  let H (i) := (fun s => (f s).1) '' B i
  have k (i) : IsCompact (H i) :=
    (cp i).image_of_continuousOn (c.fst.mono (fun _ m => (sub i m).1))
  have d : Pairwise fun i j => Disjoint (H i) (H j) := by
    intro i l ne
    apply disjoint_image_image
    intro s m t n eq
    have z := j (sub i m).1 (sub l n).1 (Prod.ext eq ((sub i m).2.trans (sub l n).2.symm))
    exact disjoint_left.mp (dis ne) m (z.symm ▸ n)
  have good : (⋃ i, H i) ×ˢ {u} ⊆ Fᶜ := by
    rintro ⟨z,x⟩ ⟨y,mx⟩
    change x = u at mx
    subst x
    obtain ⟨i,s,m,h⟩ := mem_iUnion.mp y
    change (f s).1 = z at h
    obtain rfl := h
    exact (show ((f s).1,u) = f s from Prod.ext rfl (sub _ m).2.symm) ▸ free _ (sub _ m)
  obtain ⟨V,O,o,a,b,y,p⟩ := generalized_tube_lemma (isCompact_iUnion k) isCompact_singleton
    cf.isOpen_compl good
  obtain ⟨W,r,l⟩ := finite_rooms (fun i => (k i).isClosed) (fun _ => o)
    (fun i => (subset_iUnion H i).trans b) d
  choose g cg bound vanish full using fun i => plateau (k i).isClosed (r i).1 (r i).2.1
  have g0 (i) (z) (n : g i z ≠ 0) : z ∈ W i := by_contra fun h => n (vanish i z h)
  refine ⟨⟨g,cg,bound,fun i j e z n => vanish j z
    (disjoint_left.mp (l e) (g0 _ _ n))⟩,O,a.mem_nhds (y rfl),?_,?_⟩
  · intro x m t i
    exact vanish i _ fun q => p ⟨(r i).2.2 (subset_closure q),t⟩ m
  intro i s m
  exact (c.fst s (sub _ m).1).eventually (full i _ (mem_image_of_mem _ m))

end
end Tame.Clear

end
