module

public import Intrexagon.CountableRooms

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def Sweeps (f : ℝ → Strip) (I : Set ℝ) (R : ℝ → ℝ → Prop) (F : Set Strip) (D : Set Z) :=
  ∀ K, IsCompact K → K ⊆ D → ∃ M, Sweep f I R F D K M

variable {f : ℝ → Strip} {I : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {D K : Set Z}
  {s t δ : ℝ} {x : Strip} {M : Strip ≃ₜ Strip}
variable {ι : Type} {X U : Set Z} {P : Set Z → Prop}
  {B W : ι → Set Z} {G : ι → Strip ≃ₜ Strip}

theorem place_sweeps [Countable ι] (op : ∀ i, IsOpen (W i))
    (apart : Pairwise fun i j => Disjoint (W i) (W j))
    (tail : ∀ ε > 0, ∀ᶠ i in cofinite, SmallSet (W i) ε)
    (inside : ∀ i, B i ⊆ W i) (cover : K ⊆ ⋃ i, B i)
    (p : ∀ i, Sweep f I R F (W i) (B i) (G i)) (c : ContinuousOn f I) :
    ∃ M, Sweep f I R F (⋃ i, W i) K M ∧
      (∀ i x, x.2 ∈ W i → M x = G i x) := by
  let S (i) := (Prod.snd ⁻¹' W i : Set Strip)
  have dis : Pairwise fun i j => Disjoint (S i) (S j) :=
    fun _ _ n => Disjoint.preimage _ (apart n)
  obtain ⟨M,m,y,z⟩ := countable_place dis (fun i x n => (p i).outside x n)
    (fun i => (p i).approx)
    (fun ε h => (tail ε h).mono fun i v => short_in_patch (p i).height (p i).outside h v)
  have off (x : Strip) (n : x.2 ∉ ⋃ i, W i) : M x = x :=
    z x fun i k => n (mem_iUnion.mpr ⟨i,k⟩)
  have on (i) (x : Strip) (h : x.2 ∈ W i) : M x = G i x := y _ x h
  have same (i) (x : Strip) : (M x).2 ∈ W i ↔ x.2 ∈ W i := by
    have stays (y : Strip) : (G i y).2 ∈ W i ↔ y.2 ∈ W i := stays_in_patch (p i).outside
    constructor
    · intro m
      have v := (stays ((G i).symm (M x))).mp (by rwa [Homeomorph.apply_symm_apply])
      have e := M.injective ((on i _ v).trans ((G i).apply_symm_apply _))
      exact e ▸ v
    intro h
    rw [on i x h]
    exact (stays x).mpr h
  refine ⟨M,⟨m,?_,?_,off,?_,?_⟩,on⟩
  · intro x
    by_cases n : x.2 ∈ ⋃ i, W i
    · obtain ⟨i,w⟩ := mem_iUnion.mp n
      rw [on i x w,(p i).height]
    rw [off x n]
  · intro x g
    by_cases n : x.2 ∈ ⋃ i, W i
    · obtain ⟨i,w⟩ := mem_iUnion.mp n
      exact (on i x w).trans ((p i).fixed g)
    exact off x n
  · intro s b v
    obtain ⟨i,h⟩ := mem_iUnion.mp v
    obtain ⟨L,l⟩ := (p i).chart _ b h
    refine ⟨L,?_⟩
    filter_upwards [l,(c.snd s b).preimage_mem_nhdsWithin ((op i).mem_nhds h)] with t k r
    rw [on i (f t) r,k]
  · intro s b t v r e
    have both (i) : (f s).2 ∈ W i ↔ (f t).2 ∈ W i := by rw [← same i,e,same]
    have zero : M (f s) = f s ∧ M (f t) = f t := by
      by_cases n : (f s).2 ∈ ⋃ i, W i
      · obtain ⟨i,w⟩ := mem_iUnion.mp n
        rw [on i _ w,on i _ ((both i).mp w)] at e ⊢
        have h := (p i).remaining _ b _ v r e
        exact ⟨h.1,h.2.1⟩
      refine ⟨off _ n,off _ ?_⟩
      intro w
      obtain ⟨i,h⟩ := mem_iUnion.mp w
      exact n (mem_iUnion.mpr ⟨i,(both i).mpr h⟩)
    refine ⟨zero.1,zero.2,?_⟩
    intro k
    obtain ⟨i,h⟩ := mem_iUnion.mp (cover k)
    have w := inside i h
    rw [on i _ w,on i _ ((both i).mp w)] at e
    exact ((p i).remaining _ b _ v r e).2.2 h

theorem Family.glue [Countable ι] (a : Family X U P δ B W)
    (p : ∀ i, Sweep f I R F (W i) (B i) (G i)) (c : ContinuousOn f I) (d : 0 < δ) :
    ∃ M, Sweep f I R F (⋃ i, W i) (X ∩ U) M ∧ Stack.Small M δ := by
  obtain ⟨M,h,on⟩ := place_sweeps a.op a.dis a.tail a.inside a.cover p c
  refine ⟨M,h,?_⟩
  intro x
  by_cases n : x.2 ∈ ⋃ i, W i
  · obtain ⟨i,w⟩ := mem_iUnion.mp n
    rw [on i x w]
    exact short_in_patch (p i).height (p i).outside d (a.small i) x
  rw [h.outside x n,dist_self]
  exact d

theorem Offers.global (a : Offers X U (Sweeps f I R F))
    (k : IsCompact X) (q : IsTotallyDisconnected X)
    (o : IsOpen U) (c : ContinuousOn f I) (d : 0 < δ) :
    ∃ D ⊆ U, ∃ M, Sweep f I R F D (X ∩ U) M ∧ Stack.Small M δ := by
  obtain ⟨ι,b,K,D,v⟩ := a.family k q o d
  choose G g using fun i => v.hold i _ (v.comp i) (v.inside i)
  exact ⟨_,iUnion_subset v.loc,v.glue g c d⟩

theorem global_sweep (l : s < t) (c : ContinuousOn f (Icc s t)) (j : InjOn f (Icc s t))
    (q : ∀ v, Thin f (Icc s t) v) (cf : IsClosed F)
    (e : Graph.Thin (bad f (Icc s t) R)) (k : IsCompact X) (h : IsTotallyDisconnected X)
    (o : IsOpen U) (a : ∀ v ∈ X ∩ U, UniformAt f (Icc s t) R v ∧ Free f (Icc s t) F v)
    (d : 0 < δ) :
    ∃ D ⊆ U, ∃ M, Sweep f (Icc s t) R F D (X ∩ U) M ∧ Stack.Small M δ := by
  apply Offers.global _ k h o c d
  intro x m
  obtain ⟨p,r⟩ := a x m
  obtain ⟨ρ,b,w⟩ := p.sweep l c j (q x) cf r e
  exact ⟨ball x ρ,ball_mem_nhds _ b,fun D op z K v i => w K D v i op z⟩

end
end Tame.Clear

end
