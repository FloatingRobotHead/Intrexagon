module

public import Intrexagon.PolyFan

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown NormedSpace
noncomputable section

variable {d : Plane → R3} {D : Set Plane} {S : Set R3} {x : R3}

theorem fan_at_zero (p : Form D d) (c : ContinuousOn d D)
    (i : InjOn d D) (b : D ∈ 𝓝 0) :
    ∃ v, Fan v ∧ ∃ f : Plane → R3, ContinuousOn f slab ∧ InjOn f slab ∧ f 0 = d 0 ∧
      f '' slab ⊆ d '' D ∧ ∀ z, v z = f z - d 0 := by
  obtain ⟨A,a,j⟩ := p
  obtain ⟨r,t,w⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem b (active c (mem_of_mem_nhds b) a))
  let f (z : Plane) := d (r • z)
  let v (z : Plane) := f z - d 0
  have u (z : Plane) (l : z ∈ slab) : r • z ∈ closedBall (0:Plane) r := by
    rw [mem_closedBall,dist_zero_right,norm_smul_of_nonneg t.le]
    exact mul_le_of_le_one_right t.le l
  have m : MapsTo (fun z => r • z) slab D := fun _ h => (w (u _ h)).1
  have cf : ContinuousOn f slab := c.comp (continuous_const_smul r).continuousOn m
  have jf : InjOn f slab := i.comp (smul_right_injective _ t.ne').injOn m
  refine ⟨v,?_,f,cf,jf,by simp [f],?_,fun _ => rfl⟩
  · have hd : Form slab f := Form.comp (D := D) (f := d) ⟨A,a,j⟩ ((Writes.ident slab id).smul r) m
    have l : Disk v := ⟨cf.sub continuousOn_const,fun z hz y hy e =>
      jf hz hy (sub_left_inj.mp e),hd.sub (Writes.const slab id _)⟩
    refine linear_fan l (a.image (fun g : Plane →ᵃ[ℝ] R3 => r • g.linear)) ?_
    intro z h
    obtain ⟨g,s,e⟩ := j _ (m h)
    have k : d 0 = g 0 := (w (u _ h)).2 g s (m h) e
    refine ⟨_,mem_image_of_mem _ s,?_⟩
    change d (r • z) - d 0 = r • g.linear z
    rw [e,id_eq,k,show g (r • z) = g.linear (r • z) + g 0 from congrFun g.decomp _,
      map_smul,add_sub_cancel_right]
  rintro _ ⟨z,h,rfl⟩
  exact mem_image_of_mem d (m h)

theorem shift_pl (x : R3) : PL.Both (Homeomorph.subRight x) := by
  constructor
  · exact fun D _ => (Writes.ident D id).sub (Writes.const D id x)
  exact fun D _ => (Writes.ident D id).add (Writes.const D id x)

theorem Surface.pl_chart (o : Surface S) (p : Form D d) (c : ContinuousOn d D)
    (i : InjOn d D) (b : D ∈ 𝓝 0) (l : MapsTo d D S) (e : d 0 = x) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E x = 0 ∧ Sides.LocalPlane S E x := by
  have m : x ∈ S := e ▸ l (mem_of_mem_nhds b)
  obtain ⟨v,h,g,a,j,q,w,r⟩ := fan_at_zero p c i b
  rw [e] at q r
  have s : MapsTo g slab S := image_subset_iff.mp (w.trans (image_subset_iff.mpr l))
  have n := o.opens a j s (slab_nhds zero_inner)
  rw [q] at n
  have u : ∀ᶠ y in 𝓝 x, y ∈ S ↔ y-x ∈ v '' slab := by
    filter_upwards [eventually_nhdsWithin_iff.mp n] with y a
    constructor
    · intro k
      obtain ⟨z,t,rfl⟩ := a k
      exact ⟨z,t,r z⟩
    rintro ⟨z,t,b⟩
    rw [r,sub_left_inj] at b
    exact b ▸ s t
  obtain ⟨E,b,z,k⟩ := h.loop.level h.link_cube
  have t : Tendsto (fun y => y-x) (𝓝 x) (𝓝 (0:R3)) := by
    have r : Continuous (fun y => y-x) := continuous_id.sub continuous_const
    simpa only [sub_self] using r.tendsto x
  refine ⟨(Homeomorph.subRight x).trans E,(shift_pl x).trans b,
    by change E (x-x) = 0; rwa [sub_self],?_⟩
  filter_upwards [u,t.eventually h.near] with y a l
  change y ∈ S ↔ (E (y-x)).1 = 0
  by_cases e : y-x = 0
  · rw [e,z,sub_eq_zero.mp e]
    exact iff_of_true m rfl
  exact (a.trans (l e)).trans (k _ e)

theorem Round.chart (p : Round S) (m : x ∈ S) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E x = 0 ∧ Sides.LocalPlane S E x := by
  have o := p.surface
  obtain ⟨f,a⟩ := p
  rw [← a.eq] at m
  obtain ⟨z,h,rfl⟩ := m
  let D := sectionAt z ⁻¹' cube
  have b : D ∈ 𝓝 0 := section_in h
  have k : MapsTo (sectionAt z) D cube := fun _ l => l
  exact o.pl_chart (a.pl.comp ((section_form z).mono (subset_univ _)) k)
    (a.cont.comp (section_cont z).continuousOn k) (a.inj.comp (section_inj z).injOn k)
    b (fun _ l => a.sub (k l)) (congrArg f (section_zero h))

theorem Round.flat (p : Round S) : Sides.Flat S Plane := by
  intro x m
  obtain ⟨E,_,_,k⟩ := p.chart m
  exact ⟨E,k⟩

open Sides
variable {f : R3 → ℝ}

def LevelAt (S : Set R3) (f : R3 → ℝ) (x : R3) :=
  ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E x = 0 ∧ LocalPlane S E x ∧ Coat.Oriented f E x

theorem LevelAt.zero (p : LevelAt S f x) : f x = 0 := by
  obtain ⟨E,_,e,_,m⟩ := p
  have h := Filter.Eventually.self_of_nhds m
  rwa [e,show (0:R3).1 = 0 from rfl,dir_zero] at h

theorem level_of_chart (n : Nearby S f x)
    (c : ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E x = 0 ∧ LocalPlane S E x) :
    LevelAt S f x := by
  obtain ⟨E,b,e,q⟩ := c
  rcases n.unique (fun _ => q.two) q.nearby with j|j
  · exact ⟨E,b,e,q,j⟩
  have g : PL.Both (Homeomorph.neg R3) :=
    ⟨fun D _ => (Writes.ident D id).neg,fun D _ => (Writes.ident D id).neg⟩
  refine ⟨E.trans _,b.trans g,by change -E (x) = 0; rw [e,neg_zero],?_,?_⟩
  · filter_upwards [q] with y i
    change y ∈ S ↔ -(E y).1 = 0
    rw [neg_eq_zero,i]
  filter_upwards [j] with y t
  change f y = Sides.dir (-(E y).1)
  rw [dir_flip]; exact t

theorem Round.level_at (p : Round S) (a : ∀ y, Signed S f y) (m : x ∈ S) :
    LevelAt S f x := level_of_chart (Eventually.of_forall a) (p.chart m)

end
end Tame.Poly

end
