module

public import Intrexagon.HeightRooms

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {f : ℝ → Strip} {I : Set ℝ} {R : ℝ → ℝ → Prop} {T : Set Z} {s t : ℝ} {u : Z}
  {x : Strip}
variable {a b : ℝ} {B : Set ℝ} {p : ℝ → Prop}

structure Trace (f : ℝ → Strip) (I B : Set ℝ) (p : ℝ → Prop) (u : Z) (A : Set ℝ) : Prop where
  compact : IsCompact A
  sub : A ⊆ I
  keep : ∀ s ∈ A, p s
  thick : ∀ s ∈ B, A ∈ 𝓝[I] s
  conn : IsConnected (Tip.shadow f A)
  other : ∃ v ∈ Tip.shadow f A, v ≠ u

theorem enlarge (l : a < b) (c : ContinuousOn f (Icc a b)) (q : Thin f (Icc a b) u)
    (k : IsCompact B) (n : B.Nonempty) (h : B ⊆ visits f (Icc a b) u)
    (w : ∀ s ∈ B, ∀ᶠ t in 𝓝[Icc a b] s, p t) :
    ∃ A, Trace f (Icc a b) B p u A := by
  let I := Icc a b
  choose L R lt sub m g using fun x : B => Tip.window l (h x.property).1 (w x x.property)
  let J (x) := Icc (L x) (R x)
  let U (x) := interior {s | s ∈ I → s ∈ J x}
  have card (x : B) : (x : ℝ) ∈ U x :=
    mem_interior_iff_mem_nhds.mpr (eventually_nhdsWithin_iff.mp (m x))
  obtain ⟨r,v⟩ := k.elim_finite_subcover U (fun _ => isOpen_interior)
    (fun t y => mem_iUnion.mpr ⟨⟨t,y⟩,card _⟩)
  let A := ⋃ i : r, J i.val
  have thick (s) (y : s ∈ B) : A ∈ 𝓝[I] s := by
    obtain ⟨i,z,t⟩ := mem_iUnion₂.mp (v y)
    have w : J i ∈ 𝓝[I] s := eventually_nhdsWithin_iff.mpr (mem_interior_iff_mem_nhds.mp t)
    exact mem_of_superset w (subset_iUnion (fun j : r => J j.val) ⟨i,z⟩)
  obtain ⟨s,y⟩ := n
  have sa := mem_of_mem_nhdsWithin (h y).1 (thick s y)
  obtain ⟨i,z⟩ := mem_iUnion.mp sa
  obtain ⟨t,b0,e⟩ := Tip.separates q (lt i.val) (sub _)
  have hit : u ∈ Tip.shadow f A := ⟨s,sa,(h y).2⟩
  refine ⟨A,isCompact_iUnion fun _ => isCompact_Icc,iUnion_subset (fun i => sub i.val),
    ?_,thick,⟨⟨u,hit⟩,?_⟩,⟨(f t).2,⟨t,mem_iUnion.mpr ⟨i,b0⟩,rfl⟩,e⟩⟩
  · intro x m
    obtain ⟨j,y⟩ := mem_iUnion.mp m
    exact g j.val x y
  unfold Tip.shadow A
  rw [image_iUnion]
  refine isPreconnected_iUnion ⟨u,mem_iInter.mpr ?_⟩ ?_
  · intro j
    exact ⟨j.val.val,mem_of_mem_nhdsWithin (h j.val.property).1 (m j.val),(h j.val.property).2⟩
  intro j
  exact isPreconnected_Icc.image _ (c.snd.mono (sub j.val))

variable {ι : Type} {A : ι → Set ℝ}

theorem trace_field [Finite ι] (c : ContinuousOn f I)
    (k : ∀ i, IsCompact (A i)) (s : ∀ i, A i ⊆ I)
    (v : ∀ i, IsConnected (Tip.shadow f (A i)))
    (other : ∀ i, ∃ x ∈ Tip.shadow f (A i), x ≠ u) :
    ∃ ρ > 0, Field (ball u ρ) (fun i => Tip.shadow f (A i)) := by
  choose x m n using other
  have e : ∀ᶠ w in 𝓝 u, ∀ i, w ≠ x i := eventually_all.mpr fun i =>
    isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm (n i))
  obtain ⟨ρ,p,z⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨ρ,p,isOpen_ball,fun i => (k i).image_of_continuousOn (c.snd.mono (s i)),
    ball u ρ,Subset.rfl,isBounded_ball,?_⟩
  intro i
  exact IsConnected.union ⟨x i,m i,fun y => z y i rfl⟩ (v i) (square_exterior u p)

theorem seeded_disk [Finite ι] {B : ι → Set ℝ} {h : Profile ι} {V : ι → Set ℝ}
    (l : a < b) (c : ContinuousOn f (Icc a b)) (q : Thin f (Icc a b) u)
    (k : ∀ i, IsCompact (B i)) (n : ∀ i, (B i).Nonempty)
    (s : ∀ i, B i ⊆ visits f (Icc a b) u) (cover : visits f (Icc a b) u ⊆ ⋃ i, B i)
    (g : ∀ i, ∀ s ∈ B i, ∀ᶠ t in 𝓝[Icc a b] s, h.gate i (f t).1 = 1)
    (o : ∀ i, IsOpen (V i)) (b0 : ∀ i, B i ⊆ V i) (t : T ∈ 𝓝 u) :
    ∃ ρ > 0, ball u ρ ⊆ T ∧ ∃ A : ι → Set ℝ,
      (∀ i, A i ⊆ Icc a b ∩ V i) ∧ (∀ i, ∃ x ∈ visits f (Icc a b) u, A i ∈ 𝓝[Icc a b] x) ∧
      Field (ball u ρ) (fun i => Tip.shadow f (A i)) ∧
      ∀ s ∈ Icc a b, (f s).2 ∈ ball u ρ →
        ∃ i, s ∈ A i ∧ ∀ᶠ t in 𝓝[Icc a b] s, h.gate i (f t).1 = 1 := by
  choose A y using fun i => enlarge l c q (k i) (n i) (s i)
    (p := fun t => t ∈ V i ∧ h.gate i (f t).1 = 1)
    (fun r m => by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((o i).mem_nhds (b0 i m)),g i r m] with x a b using ⟨a,b⟩)
  obtain ⟨r,p,z⟩ := trace_field c (fun i => (y i).compact) (fun i => (y i).sub)
    (fun i => (y i).conn) (fun i => (y i).other)
  let P (x) := ∃ i, x ∈ A i ∧ ∀ᶠ t in 𝓝[Icc a b] x, h.gate i (f t).1 = 1
  have near : ∀ x ∈ Icc a b, (f x).2 = u → ∀ᶠ w in 𝓝[Icc a b] x, P w := by
    intro x m f0
    obtain ⟨i,w⟩ := mem_iUnion.mp (cover ⟨m,f0⟩)
    have r := (y i).thick _ w
    filter_upwards [r,eventually_eventually_nhdsWithin.mpr (g i x w)] with v t e using ⟨i,t,e⟩
  obtain ⟨d,pd,a0⟩ := Tip.localize isCompact_Icc c.snd near
  obtain ⟨ρ,pρ,v⟩ := Metric.mem_nhds_iff.mp
    (inter_mem t (inter_mem (ball_mem_nhds _ p) (ball_mem_nhds _ pd)))
  refine ⟨ρ,pρ,fun _ m => (v m).1,A,fun i _ m => ⟨(y i).sub m,((y i).keep _ m).1⟩,?_,
    z.restrict (fun _ m => (v m).2.1) isOpen_ball,fun _ m a => a0 _ m (v a).2.2⟩
  intro i
  obtain ⟨x,r⟩ := n i
  exact ⟨x,s i r,(y i).thick _ r⟩

end
end Tame.Clear

end
