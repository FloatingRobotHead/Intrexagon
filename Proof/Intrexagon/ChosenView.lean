module

public import Intrexagon.ViewFamily
public import Intrexagon.FullBlock

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

structure Chosen (J : Camera) (K : Knot) (p t : ℝ) : Prop where
  faithful : Faithful J
  tp : t < p
  pt : p < t+1
  front : 0 < J.L (ray K p t)
  zero : signal J K p t = 0
  flat : Flat (signal J K p) p
  near : ∀ x, ∃ᶠ u in 𝓝 p, signed J K p x u ≠ 0
  clean : NoTies J K p t
  rev : NoTies J K.back (-p) (backwards t)

variable {J : Camera} {K : Knot} {p t : ℝ} {C : Set ℝ}

theorem Family.selected (a : Family J K t C) :
    ∀ᶠ q : C in residual C, 0 < J.L (ray K q t) → Chosen J K q t := by
  filter_upwards [a.clean,a.reverse_clean] with q f b h
  obtain ⟨tq,qt⟩ := a.time q.property
  refine ⟨a.faithful,tq,qt,h,?_,?_,a.near q.property,f,b⟩
  · rw [a.plane q.property]
    simp [signal,ray]
  rw [a.plane q.property]
  exact a.level q q.property

theorem Chosen.mark (a : Chosen J K p t) :
    AtPlane J K p t (planeSites J K p t).1 (planeSites J K p t).2 :=
  site a.zero a.front

theorem Chosen.flip (a : Chosen J K p t) : Chosen (opposite J) K p t :=
  ⟨a.faithful.opposite,a.tp,a.pt,a.front,by simp [opposite_signal,a.zero],
    by rw [opposite_signal]; exact a.flat.neg,a.near,a.clean.flip,a.rev.flip⟩

theorem back_twice (K : Knot) : K.back.back = K := by
  cases K
  simp [Knot.back]

theorem Chosen.back (a : Chosen J K p t) : Chosen J K.back (-p) (backwards t) := by
  refine ⟨a.faithful,?_,?_,by rw [back_ray]; exact a.front,by rw [back_signal]; exact a.zero,
    ?_,?_,a.rev,?_⟩
  · exact back_lt_neg.mpr a.pt
  · rw [back_add_one]; exact neg_lt_neg a.tp
  · have e : Tendsto Neg.neg (𝓝 (-p)) (𝓝 p) := by simpa using continuous_neg.tendsto (-p)
    filter_upwards [e.eventually a.flat] with u hu
    simpa [signal,ray,Knot.back] using hu
  · intro x
    apply (continuous_neg.tendsto p).frequently
    simpa [signed,ray,Knot.back] using a.near x
  · rw [back_twice,neg_neg,back_back]
    exact a.clean

theorem NoTies.sub {F : Set (Set ℝ)} (a : NoTies J K p t)
    (inc : F ⊆ catalog (signal J K p) t) :
    Clean (J.X ∘ K.curve) (J.L ∘ K.curve) F p :=
  fun S s T u => a S (inc s) T (inc u)

theorem Chosen.tests (a : Chosen J K p t) : Tests J K p := by
  have h : Ready J K {u | signal J K p u = 0} p :=
    ⟨a.faithful,a.flat,a.near,fun _ u => u,a.clean.sub subset_union_left⟩
  rintro i j k l x z pos (⟨jx,xk,av⟩|⟨ix,xj,av⟩)
  · exact h.first z jx xk pos av
  exact h.second z ix xj pos av

theorem Chosen.rules (a : Chosen J K p t) : Rules J K p := by
  rintro i j k l z (w|w)
  · exact success_test a.tests a.back.tests z w
  exact success_test a.flip.tests a.flip.back.tests z.opposite (by rwa [opposite_signal])

theorem Chosen.full (a : Chosen J K p t) : FullRule J K p := by
  have sub : extended (signal J K p) ⊆ catalog (signal J K p) t :=
    union_subset_union_right _ (image_mono (fun _ h => Or.inr (Or.inr h)))
  intro i j k l z h g
  by_contra no
  exact no ((a.clean.sub sub).block a.faithful z h g (a.rules.flat z h g no))

end
end Tame.Level

end
