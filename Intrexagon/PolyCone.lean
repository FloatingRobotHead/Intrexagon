module

public import Intrexagon.PolyFaces

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown NormedSpace
noncomputable section

abbrev dir (x : R3) := NormedSpace.normalize x
def extend (f : R3 → R3) (x : R3) := ‖x‖ • f (dir x)

variable {f g : R3 → R3} {x : R3}

theorem dir_mem (h : x ≠ 0) : dir x ∈ cube := cube_iff.mpr (norm_normalize h)

theorem extend_zero (f : R3 → R3) : extend f 0 = 0 := by simp [extend]

theorem extend_norm (p : MapsTo f cube cube) (x : R3) : ‖extend f x‖ = ‖x‖ := by
  by_cases e : x = 0
  · rw [e,extend_zero]
  rw [extend,norm_smul_of_nonneg (norm_nonneg x),cube_iff.mp (p (dir_mem e)),mul_one]

theorem extend_dir (p : MapsTo f cube cube) (h : x ≠ 0) : dir (extend f x) = f (dir x) := by
  rw [dir,extend,normalize_smul_of_pos (norm_pos_iff.mpr h)]
  exact normalize_eq_self_of_norm_eq_one (cube_iff.mp (p (dir_mem h)))

theorem extend_left (p : MapsTo f cube cube) (l : LeftInvOn g f cube) :
    LeftInverse (extend g) (extend f) := by
  intro x
  by_cases e : x = 0
  · rw [e,extend_zero,extend_zero]
  rw [extend,extend_norm p,extend_dir p e,l (dir_mem e)]
  exact norm_smul_normalize x

theorem dir_cont (e : x ≠ 0) : ContinuousAt dir x :=
  (continuousAt_id.norm.inv₀ (norm_pos_iff.mpr e).ne').smul continuousAt_id

theorem extend_cont (c : ContinuousOn f cube)
    (h : ∀ x, ‖extend f x‖ ≤ ‖x‖) : Continuous (extend f) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases e : y = 0
  · subst y
    apply Metric.continuousAt_iff.mpr
    intro ε a
    refine ⟨ε,a,fun z m => ?_⟩
    rw [extend_zero,dist_zero_right]
    exact (h z).trans_lt (by simpa using m)
  have lim : Tendsto dir (𝓝 y) (𝓝[cube] (dir y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨dir_cont e,(eventually_ne_nhds e).mono fun z h => dir_mem h⟩
  exact continuousAt_id.norm.smul (show ContinuousAt (f ∘ dir) y from
    (c _ (dir_mem e)).tendsto.comp lim)

theorem extend_form (p : Form cube f) : Form univ (extend f) := by
  obtain ⟨A,t,k⟩ := p
  have := t.fintype
  let F (a : A) (x : R3) := a.val.linear x + ‖x‖ • a.val 0
  have i := Writes.ident (univ : Set R3) id
  have h (a : A) : Form univ (F a) :=
    (i.post a.val.linear.toAffineMap).add (i.norm3.act (a.val 0))
  refine Writes.select F h ?_
  intro y _
  by_cases e : y = 0
  · obtain ⟨a,m,_⟩ := k (up (rim 0)) (half_mem (rim_norm _).le abs_one)
    exact ⟨⟨a,m⟩,by simp [F,e,extend_zero]⟩
  obtain ⟨a,m,l⟩ := k _ (dir_mem e)
  refine ⟨⟨a,m⟩,?_⟩
  change extend f y = a.linear y + ‖y‖ • a 0
  rw [extend,l,id_eq,show a (dir y) = a.linear (dir y) + a 0 from congrFun a.decomp _,
    smul_add,← map_smul,dir,norm_smul_normalize]

theorem cone_map (p : Param f cube) (q : Param g cube) (a : LeftInvOn g f cube)
    (b : LeftInvOn f g cube) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ ∀ y, E y = extend f y := by
  let E : R3 ≃ₜ R3 := ⟨⟨extend f,extend g,extend_left p.sub a,extend_left q.sub b⟩,
    extend_cont p.cont (fun x => (extend_norm p.sub x).le),
    extend_cont q.cont (fun x => (extend_norm q.sub x).le)⟩
  exact ⟨E,⟨fun D _ => (extend_form p.pl).mono (subset_univ D),
    fun D _ => (extend_form q.pl).mono (subset_univ D)⟩,fun _ => rfl⟩

theorem Param.inverse {S : Set R3} (p : Param f S) :
    ∃ g, ContinuousOn g S ∧ Form S g ∧ InjOn g S ∧ g '' S = cube ∧
      LeftInvOn g f cube ∧ LeftInvOn f g S := by
  obtain ⟨g,a,b⟩ := p.pair.map_on hemispheres
  obtain ⟨c,w,i,t⟩ := p.pair.transport hemispheres a b
  rw [← p.pair_eq] at c w i t
  rw [← cover_cube] at t
  have l : LeftInvOn g f cube := by
    rw [cover_cube]
    rintro _ (⟨x,m,rfl⟩|⟨x,m,rfl⟩)
    · exact a x m
    exact b x m
  refine ⟨g,c,w,i,t,l,?_⟩
  rw [← p.eq]
  rintro _ ⟨x,m,rfl⟩
  rw [l m]

theorem equator {f : R3 → R3} {d : Plane → R3} (p : Param f cube)
    (h : ∀ z ∈ slab, f (up z) = d z) (a : x ∈ cube) :
    f x ∈ range (d ∘ rim) ↔ x.1 = 0 := by
  have v (s : T) : f (0,rim s) = d (rim s) := by
    rw [← h _ (rim_norm _).le,show up (rim s) = _ from half_eq (mem_range_self _)]
  constructor
  · rintro ⟨s,l⟩
    have m : ((0,rim s) : R3) ∈ cube := by rw [cube_iff,Prod.norm_mk,norm_zero,rim_norm,max_eq_right zero_le_one]
    rw [← p.inj m a ((v s).trans l)]
  intro e
  have k : x.2 ∈ edge := by
    rw [cube_iff,Prod.norm_def,e,norm_zero,max_eq_right (norm_nonneg _)] at a
    exact edge_iff.mpr a
  obtain ⟨s,r⟩ := k
  exact ⟨s,(v s).symm.trans (congrArg f (Prod.ext e.symm r))⟩

theorem Loop.level {L : Set R3} (j : Loop L) (m : L ⊆ cube) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E 0 = 0 ∧
      ∀ y ≠ 0, dir y ∈ L ↔ (E y).1 = 0 := by
  obtain ⟨d,g,t,i,rfl⟩ := cube_round.jordan j m
  obtain ⟨f,p,h,_⟩ := t.param
  rw [← i] at p
  obtain ⟨k,c,w,u,v,l,r⟩ := p.inverse
  have q : Param k cube := ⟨c,u,w,v⟩
  obtain ⟨E,b,e⟩ := cone_map q p r l
  refine ⟨E,b,(e _).trans (extend_zero _),fun y n => ?_⟩
  have z := dir_mem n
  have a := equator p h (q.sub z)
  rw [r z] at a
  rw [a,e,extend,Prod.smul_fst,smul_eq_mul,mul_eq_zero,or_iff_right (norm_ne_zero_iff.mpr n)]

end
end Tame.Poly

end
