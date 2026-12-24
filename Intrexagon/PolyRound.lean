module

public import Intrexagon.PolyHemis

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

structure Param (f : R3 → R3) (S : Set R3) : Prop where
  cont : ContinuousOn f cube
  inj : InjOn f cube
  pl : Form cube f
  eq : f '' cube = S

def Round (S : Set R3) : Prop := ∃ f, Param f S

variable {S V : Set R3} {f : R3 → R3} {d g : Plane → R3}

theorem Param.sub (p : Param f S) : MapsTo f cube S := image_subset_iff.mp p.eq.subset
theorem Param.round (p : Param f S) : Round S := ⟨_,p⟩

theorem Pair.param (p : Pair d g) :
    ∃ f, Param f (d '' slab ∪ g '' slab) ∧ (∀ x ∈ slab, f (up x) = d x) ∧
      (∀ x ∈ slab, f (down x) = g x) := by
  obtain ⟨f,a,b⟩ := hemispheres.map_on p
  have ⟨c,w,i,e⟩ := hemispheres.transport p a b
  rw [← cover_cube] at c w i e
  exact ⟨f,⟨c,i,w,e⟩,a,b⟩

theorem Pair.round (p : Pair d g) : Round (d '' slab ∪ g '' slab) :=
  ⟨_,p.param.choose_spec.1⟩

theorem cube_round : Round cube := ⟨id,continuousOn_id,injOn_id _, Writes.ident _ _,image_id _⟩

theorem Param.pair (p : Param f S) : Pair (f ∘ up) (f ∘ down) := by
  have a {e : ℝ} (h : |e| = 1) : Disk (f ∘ halfShell e) := by
    have m : MapsTo (halfShell e) slab cube := fun _ l => half_mem l h
    have d := half_disk (show e ≠ 0 by intro n; simp [n] at h)
    exact ⟨p.cont.comp d.cont m,p.inj.comp d.inj m,p.pl.comp d.pl m⟩
  refine ⟨a (by norm_num),a (by norm_num),fun x h => congrArg f (hemispheres.eq h),
    disjoint_left.mpr ?_⟩
  rintro _ ⟨x,k,rfl⟩ ⟨y,l,u⟩
  have r : down y = up x := p.inj (half_mem (inner_slab l) (by norm_num : |(-1:ℝ)| = 1))
    (half_mem (inner_slab k) abs_one) u
  exact disjoint_left.mp hemispheres.dis ⟨x,k,rfl⟩ ⟨y,l,r⟩

theorem Param.pair_eq (p : Param f S) : S = (f ∘ up) '' slab ∪ (f ∘ down) '' slab := by
  rw [← p.eq,cover_cube,image_union,image_comp,image_comp]

theorem Round.pair (p : Round S) : ∃ d g, Pair d g ∧ S = d '' slab ∪ g '' slab := by
  obtain ⟨f,h⟩ := p
  exact ⟨_,_,h.pair,h.pair_eq⟩

theorem Round.compact (p : Round S) : IsCompact S := by
  obtain ⟨f,h⟩ := p
  rw [← h.eq]
  exact cube_compact.image_of_continuousOn h.cont

theorem Round.connected (p : Round S) : IsPreconnected S := by
  obtain ⟨f,h⟩ := p
  rw [← h.eq]
  exact cube_connected.image _ h.cont

theorem Round.nonempty (p : Round S) : S.Nonempty := by
  obtain ⟨d,g,t,rfl⟩ := p.pair
  exact ⟨_,Or.inl (mem_image_of_mem d (inner_slab zero_inner))⟩

theorem Round.surface (p : Round S) : Surface S := by
  obtain ⟨f,h⟩ := p
  let g := invFunOn f cube
  have k : LeftInvOn g f cube := h.inj.leftInvOn_invFunOn
  rw [← h.eq]
  refine cube_surface.transport (inverse_cont cube_compact h.cont h.inj k)
    (by rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e; rw [k hx,k hy] at e; rw [e]) ?_
  rintro _ ⟨x,t,rfl⟩
  rwa [k t]

def sectionAt (x : R3) (z : Plane) : R3 :=
  (straighten x).symm (0,z + (straighten x x).2)

theorem section_cont (x : R3) : Continuous (sectionAt x) :=
  (straighten x).symm.continuous.comp
    (continuous_const.prodMk (continuous_id.add continuous_const))

theorem section_form (x : R3) : Form univ (sectionAt x) :=
  (straighten_form x).2.comp ((Writes.const univ id (0:ℝ)).prod
    ((Writes.ident univ id).add (Writes.const univ id _))) (mapsTo_univ _ _)

theorem section_inj (x : R3) : Injective (sectionAt x) :=
  fun _ _ h => add_right_cancel (congrArg Prod.snd ((straighten x).symm.injective h))

theorem section_zero {x : R3} (h : x ∈ cube) : sectionAt x 0 = x := by
  rw [sectionAt,zero_add,← (straighten_at x).self_of_nhds.mp h,Prod.mk.eta,
    Homeomorph.symm_apply_apply]

theorem section_in {x : R3} (h : x ∈ cube) : ∀ᶠ z in 𝓝 0, sectionAt x z ∈ cube := by
  have t := (section_cont x).tendsto 0
  rw [section_zero h] at t
  filter_upwards [t.eventually (straighten_at x)] with z e
  exact e.mpr (by rw [sectionAt,Homeomorph.apply_symm_apply])

theorem Round.open_part (a : Round S) (q : Surface V) (s : S ⊆ V) (y : R3) (m : y ∈ S) :
    S ∈ 𝓝[V] y := by
  obtain ⟨f,p⟩ := a
  rw [← p.eq] at m
  obtain ⟨x,t,rfl⟩ := m
  have b : sectionAt x ⁻¹' cube ∈ 𝓝 0 := section_in t
  have j : MapsTo (sectionAt x) (sectionAt x ⁻¹' cube) cube := fun _ g => g
  have i : MapsTo (f ∘ sectionAt x) (sectionAt x ⁻¹' cube) S := p.sub.comp j
  have k := q.opens (p.cont.comp (section_cont x).continuousOn j)
    (p.inj.comp (section_inj x).injOn j) (fun _ h => s (i h)) b
  rw [comp_apply,section_zero t] at k
  exact mem_of_superset k i.image_subset

theorem Round.eq (a : Round S) (p : Round V) (s : S ⊆ V) : S = V := by
  apply Subset.antisymm s
  obtain ⟨x,h⟩ := a.nonempty
  exact fills p.connected ⟨x,s h,h⟩
    (by rw [a.compact.isClosed.closure_eq]; exact inter_subset_left)
    (fun y m => a.open_part p.surface s _ m.2)

end
end Tame.Poly

end
