module

public import Intrexagon.PolyCone

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown NormedSpace
noncomputable section

theorem finite_connected {X : Type} [TopologicalSpace X] [T1Space X]
    {S : Set X} (p : IsPreconnected S) (q : S.Finite) : S.Subsingleton := by
  intro x h y k
  by_contra n
  have d : S ⊆ {x} ∪ (S \ {x}) := by intro z m; by_cases e : z=x <;> simp [e,m]
  obtain ⟨z,_,e,_,a⟩ := isPreconnected_closed_iff.mp p _ _ isClosed_singleton
    q.sdiff.isClosed d ⟨x,h,rfl⟩ ⟨y,k,k,Ne.symm n⟩
  exact a e

structure Fan (d : Plane → R3) : Prop extends Disk d where
  zero : d 0 = 0
  ray : ∀ x ∈ slab, ∀ t ∈ Icc (0:ℝ) 1, d (t • x) = t • d x

variable {d : Plane → R3} {x y : Plane} {t : ℝ} {z : R3}

theorem scaled_slab (h : x ∈ slab) (a : t ∈ Icc (0:ℝ) 1) : t • x ∈ slab := by
  change ‖t • x‖ ≤ 1
  rw [norm_smul_of_nonneg a.1]
  exact (mul_le_of_le_one_right a.1 h).trans a.2

theorem linear_fan (p : Disk d) {S : Set (Plane →ₗ[ℝ] R3)}
    (b : S.Finite) (m : ∀ x ∈ slab, ∃ L ∈ S, d x = L x) : Fan d := by
  obtain ⟨L,_,e⟩ := m 0 (inner_slab zero_inner)
  have h : d 0 = 0 := e.trans (map_zero L)
  refine ⟨p,h,fun x k t a => ?_⟩
  rcases a.1.eq_or_lt with w|w
  · rw [← w,zero_smul,h,zero_smul]
  let B := Ioc (0:ℝ) 1
  let f (t : ℝ) := t⁻¹ • d (t • x)
  have u : MapsTo (fun t : ℝ => t • x) B slab :=
    fun _ v => scaled_slab k ⟨v.1.le,v.2⟩
  have c : ContinuousOn f B := ((show ContinuousOn (id : ℝ → ℝ) B from continuousOn_id).inv₀ (fun _ y => y.1.ne')).smul
    (p.cont.comp (continuous_id.smul continuous_const).continuousOn u)
  have l : f '' B ⊆ (fun g : Plane →ₗ[ℝ] R3 => g x) '' S := by
    rintro _ ⟨v,i,rfl⟩
    obtain ⟨g,j,r⟩ := m _ (u i)
    refine ⟨g,j,?_⟩
    unfold f
    rw [r,map_smul,inv_smul_smul₀ i.1.ne']
  have g : f t = f 1 := finite_connected (isPreconnected_Ioc.image f c)
    ((b.image _).subset l) (mem_image_of_mem f ⟨w,a.2⟩) (mem_image_of_mem f ⟨one_pos,le_rfl⟩)
  have eq := congrArg (fun z : R3 => t • z) g
  simpa only [f,inv_one,one_smul,smul_inv_smul₀ w.ne'] using eq

def link (d : Plane → R3) := dir ∘ d ∘ rim

theorem Fan.nz (p : Fan d) (a : x ∈ edge) : d x ≠ 0 := by
  intro e
  have z := p.inj (rim_subset_slab a) (inner_slab zero_inner) (e.trans p.zero.symm)
  have := edge_iff.mp a
  simp [z] at this

theorem Fan.lift (p : Fan d) (a : x ∈ edge) (l : ‖z‖ ≤ ‖d x‖) (e : dir (d x) = dir z) :
    ∃ t ∈ Icc (0:ℝ) 1, d (t • x) = z := by
  have h := norm_pos_iff.mpr (p.nz a)
  have k : ‖z‖ / ‖d x‖ ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (norm_nonneg _) h.le,(div_le_one h).mpr l⟩
  refine ⟨_,k,?_⟩
  rw [p.ray _ (rim_subset_slab a) _ k,div_eq_mul_inv,mul_smul]
  change ‖z‖ • dir (d x) = z
  rw [e,dir,norm_smul_normalize]

theorem Fan.unique (p : Fan d) (a : x ∈ edge) (b : y ∈ edge) (l : ‖d y‖ ≤ ‖d x‖)
    (e : dir (d x) = dir (d y)) : x = y := by
  obtain ⟨t,h,w⟩ := p.lift a l e
  have k := p.inj (scaled_slab (rim_subset_slab a) h) (rim_subset_slab b) w
  have t1 := congrArg norm k
  rw [norm_smul_of_nonneg h.1,edge_iff.mp a,edge_iff.mp b,mul_one] at t1
  rwa [t1,one_smul] at k

theorem Fan.loop (p : Fan d) : Loop (range (link d)) := by
  have a (s : T) : d (rim s) ≠ 0 := p.nz (mem_range_self _)
  have c : Continuous (link d) := continuous_iff_continuousAt.mpr fun s =>
    (dir_cont (a s)).comp (f := d ∘ rim) p.toDisk.trace.continuous.continuousAt
  have i : Injective (link d) := by
    intro s t h
    rcases le_total ‖d (rim t)‖ ‖d (rim s)‖ with w|w
    · exact rim_inj (p.unique (mem_range_self _) (mem_range_self _) w h)
    exact rim_inj (p.unique (mem_range_self _) (mem_range_self _) w h.symm).symm
  refine ⟨⟨_,c.isClosedEmbedding i,rfl⟩,?_⟩
  rw [link,range_comp]
  exact (project_polygon p.toDisk.poly (by rintro ⟨s,h⟩; exact a s h)).hulls

theorem Fan.link_cube (p : Fan d) : range (link d) ⊆ cube := by
  rintro _ ⟨s,rfl⟩
  exact dir_mem (p.nz (mem_range_self _))

theorem Fan.in_link (p : Fan d) (m : z ∈ d '' slab) (a : z ≠ 0) : dir z ∈ range (link d) := by
  obtain ⟨x,h,rfl⟩ := m
  have b : x ≠ 0 := fun e => a ((congrArg d e).trans p.zero)
  have k : NormedSpace.normalize x ∈ edge := edge_iff.mpr (norm_normalize b)
  obtain ⟨s,e⟩ := k
  refine ⟨s,?_⟩
  change dir (d (rim s)) = dir (d x)
  have r := p.ray (rim s) (rim_norm _).le ‖x‖ ⟨norm_nonneg _,h⟩
  rw [e,norm_smul_normalize] at r
  exact (congrArg dir (congrArg d e)).trans
    ((normalize_smul_of_pos (norm_pos_iff.mpr b) _).symm.trans (congrArg dir r.symm))

theorem Fan.near (p : Fan d) :
    ∀ᶠ y in 𝓝 (0:R3), y ≠ 0 → (y ∈ d '' slab ↔ dir y ∈ range (link d)) := by
  have c : IsCompact edge := isCompact_range rim_cont
  obtain ⟨x,h,k⟩ := c.exists_isMinOn (range_nonempty _) (p.cont.mono rim_subset_slab).norm
  filter_upwards [ball_mem_nhds (0:R3) (norm_pos_iff.mpr (p.nz h))] with y m n
  refine ⟨fun a => p.in_link a n,?_⟩
  rintro ⟨s,e⟩
  rw [mem_ball,dist_zero_right] at m
  obtain ⟨t,l,u⟩ := p.lift (mem_range_self s) (m.le.trans (k (mem_range_self s))) e
  exact ⟨_,scaled_slab (rim_norm _).le l,u⟩

end
end Tame.Poly

end
