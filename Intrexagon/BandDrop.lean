module

public import Intrexagon.BandRespect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {ι : Type*} {R : ι → ι → Prop} {D T K V B : Set Z} {u : Z} {E F H : ι → Set Z}
  {W : ι → Set (Set Z)} {i j : ι} {G : Z ≃ₜ Z}
variable {O : Set Z} {ρ : ℝ}

theorem Respects.one [DecidableEq ι] (i : ι) (g : Move D (F i) B (closure (⋃₀ W i)) G) :
    Respects D W F (Function.update F i B) := by
  classical
  intro j
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    exact ⟨_,g⟩
  rw [Function.update_of_ne h]
  exact ⟨_,Move.refl _ _ _⟩

theorem Respects.single (f : Respects D W E F) (a : Layout D R E W)
    (g : Move D (F i) B (closure (⋃₀ W i)) G)
    (b : ∀ x ∈ O, x ∈ B → x ∉ closure (⋃₀ W i)) :
    ∃ H, Respects D W F H ∧ ∀ x ∈ O, i ∉ active R H x := by
  classical
  have h := Respects.one i g
  refine ⟨_,h,?_⟩
  rintro x mx ⟨m,j,r,z⟩
  have l := (common_side a ((f.trans h).apart a.avoids) m r z).1
  rw [Function.update_self] at m
  exact b x mx m l

theorem Respects.exclude (f : Respects D W E F) (a : Layout D R E W)
    (d : Field D E) (t : sparse D T R E)
    (p : 0 < ρ) (sub : ball u ρ ⊆ D)
    (localize : ball u ρ ∩ closure (⋃₀ W i) ⊆ closure (⋃₀ contacts E W u i))
    (b : Window (⋃₀ contacts E W u i) (closure (⋃₀ contacts E W u i)) T B (ball u ρ) u) :
    ∃ H, Respects D W F H ∧ ∀ x ∈ B, i ∉ active R H x := by
  have c := f.field d
  have inc : ⋃₀ contacts E W u i ⊆ ⋃₀ W i := sUnion_mono (fun _ m => m.1)
  have avoid : Disjoint (F i) (⋃₀ contacts E W u i) :=
    disjoint_sUnion_right.mpr fun _ h => f.apart a.avoids i _ h.1
  have r := f.cover a t i
  obtain ⟨G,h⟩ := b.tight (c.comp i).isClosed avoid (c.small i p sub)
    (Subset.trans (inter_subset_inter (inter_subset_inter Subset.rfl (closure_mono inc)) sub) r)
  have stays {x} (v : x ∈ ball u ρ) : G x ∈ ball u ρ := by
    by_contra n
    exact n ((G.injective (h.off _ n).here).symm ▸ v)
  have g : Move D (F i) (G '' F i) (closure (⋃₀ W i)) G := by
    have w : Tip.Supported G u ρ := fun x n => (h.off x (not_lt.mpr n)).here
    refine ⟨h.approx,(lift_ball h.approx p w).mono sub,fun x n => h.off x (fun y => n (sub y)),rfl,?_⟩
    intro x m w
    by_cases z : x ∈ ball u ρ
    · exact (h.remain x m (localize ⟨stays z,w⟩)).2
    exact h.off x z
  apply f.single a g
  intro x m y z
  obtain ⟨_,_,_,_,k⟩ := b.gate
  exact (h.fewer ⟨y,localize ⟨(k m).1,z⟩⟩).2 m

theorem Layout.loses [Finite ι] (a : Layout D R E W) (d : Field D E)
    (q : Graph.Thin T) (t : sparse D T R E)
    (m : u ∈ D) (n : (active R E u).Nonempty) :
    ∃ i ∈ active R E u, ∃ B ∈ 𝓝 u, ∀ F, Respects D W E F →
      ∃ H, Respects D W F H ∧ ∀ x ∈ B, i ∉ active R H x := by
  obtain ⟨i,y,g⟩ := a.eligible d q t m n
  obtain ⟨r,p,z⟩ := Metric.mem_nhds_iff.mp (inter_mem (d.op.mem_nhds m) (a.buffer y.1))
  obtain ⟨B,b⟩ := g r p
  refine ⟨i,y,B,b.nb,fun _ f => f.exclude a d t p (fun _ v => (z v).1) ?_ b⟩
  rintro x ⟨w,k⟩
  rw [(a.finite i).closure_sUnion] at k
  obtain ⟨V,v,l⟩ := mem_iUnion₂.mp k
  exact closure_mono (subset_sUnion_of_mem ((z w).2 V v l)) l

def Limited {ι : Type*} (R : ι → ι → Prop) (E : ι → Set Z) (K : Set Z) (n : ℕ) :=
  ∀ x ∈ K, (active R E x).ncard ≤ n

def Round {ι : Type*} (D : Set Z) (R : ι → ι → Prop) (E : ι → Set Z)
    (W : ι → Set (Set Z)) (K : Set Z) (n : ℕ) :=
  ∀ F, Respects D W E F → ∃ H, Respects D W F H ∧ Limited R H K n

theorem Layout.nearby [Finite ι] (a : Layout D R E W) (d : Field D E)
    (q : Graph.Thin T) (t : sparse D T R E)
    (m : u ∈ D) {n : ℕ} (h : (active R E u).ncard ≤ n+1) :
    ∃ B ∈ 𝓝 u, Round D R E W B n := by
  let A := {x | active R E x ⊆ active R E u}
  have r : A ∈ 𝓝 u := d.upper u R
  rcases (active R E u).eq_empty_or_nonempty with b|b
  · refine ⟨A,r,fun F f => ⟨F,Respects.refl _ _ _,?_⟩⟩
    intro x mx
    have k := (f.fewer a a.avoids x).trans mx
    rw [b,subset_empty_iff] at k
    simp [k]
  obtain ⟨i,y,B,c,g⟩ := a.loses d q t m b
  refine ⟨A ∩ B,inter_mem r c,?_⟩
  intro F f
  obtain ⟨H,j,v⟩ := g F f
  refine ⟨H,j,?_⟩
  intro x mx
  have sub : active R H x ⊂ active R E u :=
    ⟨((f.trans j).fewer a a.avoids x).trans mx.1,fun z => v x mx.2 (z y)⟩
  exact Nat.le_of_lt_succ ((ncard_lt_ncard sub).trans_le h)

theorem Layout.round [Finite ι] (a : Layout D R E W) (d : Field D E)
    (q : Graph.Thin T) (t : sparse D T R E) (k : IsCompact K)
    (s : K ⊆ D) {n : ℕ} (h : Limited R E K (n+1)) :
    Round D R E W K n := by
  apply k.induction_on (p := fun Z => Round D R E W Z n)
  · exact fun F _ => ⟨F,Respects.refl _ _ _,fun _ m => (notMem_empty _ m).elim⟩
  · intro A B sub r F f
    obtain ⟨H,g,v⟩ := r F f
    exact ⟨H,g,fun _ m => v _ (sub m)⟩
  · intro A B ra rb F f
    obtain ⟨G,g,u⟩ := ra F f
    obtain ⟨H,b,v⟩ := rb G (f.trans g)
    refine ⟨H,g.trans b,?_⟩
    intro x m
    rcases m with m|m
    · exact (ncard_le_ncard (b.fewer a ((f.trans g).apart a.avoids) x)).trans (u _ m)
    exact v _ m
  · intro x m
    obtain ⟨A,l,y⟩ := a.nearby d q t (s m) (h _ m)
    exact ⟨A,mem_nhdsWithin_of_mem_nhds l,y⟩

theorem Layout.reduce [Finite ι] (a : Layout D R E W) (d : Field D E)
    (q : Graph.Thin T) (t : sparse D T R E) (k : IsCompact K)
    (s : K ⊆ D) {n : ℕ} (h : Limited R E K (n+1)) :
    ∃ F, Respects D W E F ∧ Limited R F K n :=
  a.round d q t k s h E (Respects.refl _ _ _)

end
end Tame.Clear

end
