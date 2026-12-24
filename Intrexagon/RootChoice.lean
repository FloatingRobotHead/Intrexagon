module

public import Intrexagon.RootSides

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {ι : Type} {D U V T B : Set Z} {u : Z} {J Y : Set ι}
  {R : ι → ι → Prop} {E : ι → Set Z} {W : ι → Set (Set Z)} {i j : ι}

theorem nested_overlap (a : Side U u) (t : sector u U ≤ sector u V) : Overlap V U u := by
  apply mem_closure_iff_frequently.mpr
  exact ((mem_closure_iff_frequently.mp a.touch).and_eventually (sector_le.mp t)).mono
    fun _ h => ⟨h.2 h.1,h.1⟩

theorem Root.escape (g : Root D u E Y U T) (a : Layout D R E W)
    (f : Field D E) (t : sparse D T R E) (q : Graph.Thin T) (m : u ∈ D)
    (hit : ∀ i, u ∈ E i) (J : Set ι) (i : ι) :
    ∃ᶠ x in 𝓝 u, x ∈ opposite (⋃₀ nearSides W U Y J i) := by
  obtain ⟨r,p,d⟩ := Metric.mem_nhds_iff.mp (f.op.mem_nhds m)
  apply escapes q (hit i) (mem_ball_self p) isOpen_ball (f.small i p d)
    (square_exterior u p).nonempty
  exact (inter_subset_inter Subset.rfl d).trans (g.cover a t J i)

theorem Root.choose (g : Root D u E Y U T) (a : Layout D R E W)
    (f : Field D E) (t : sparse D T R E) (q : Graph.Thin T) (m : u ∈ D)
    (hit : ∀ i, u ∈ E i) (fin : J.Finite) (start : (Y ∩ J).Nonempty) :
    ∃ i ∈ J, Side (⋃₀ nearSides W U Y J i) u ∧
      sector u U ≤ sector u (⋃₀ nearSides W U Y J i) := by
  let S := nearSides W U Y J
  let s := {V | V ∈ ⋃ i ∈ J, S i ∧ sector u U ≤ sector u V}
  have finite : s.Finite :=
    (fin.biUnion (fun i _ => near_finite a U Y J i)).subset fun _ h => h.1
  obtain ⟨j,y,k⟩ := start
  have nz : U ∈ s := ⟨mem_iUnion₂.mpr ⟨j,k,Or.inr ⟨y,rfl⟩⟩,le_rfl⟩
  obtain ⟨V,v,b⟩ := finite.exists_maximalFor (sector u) _ ⟨U,nz⟩
  obtain ⟨i,w,h⟩ := mem_iUnion₂.mp v.1
  have z := g.valid a m hit h
  refine ⟨i,w,Side.star (near_finite a U Y J i) (fun _ r => g.valid a m hit r) h ?_,
    v.2.trans (sector_le.mpr (Eventually.of_forall (fun _ r => subset_sUnion_of_mem h r)))⟩
  intro L l
  rcases near_flip w l with rfl|⟨r,n,e⟩
  · exact nested_overlap g.side v.2
  by_contra no
  have inc : sector u V < sector u (opposite L) := by
    refine sector_strict z.op no ?_
    exact (g.escape a f t q m hit J i).mono fun x p =>
      ⟨fun k => p (subset_closure (subset_sUnion_of_mem h k)),
        fun k => p (closure_mono (subset_sUnion_of_mem l) k)⟩
  exact inc.not_ge (b ⟨mem_iUnion₂.mpr ⟨r,n,e⟩,v.2.trans inc.le⟩ inc.le)

theorem near_closed (t : sector u U ≤ sector u V) :
    ∀ᶠ x in 𝓝 u, x ∈ closure U → x ∈ closure V := by
  obtain ⟨O,b,o,m⟩ := _root_.mem_nhds_iff.mp (sector_le.mp t)
  have e : O ∩ U ⊆ V := fun _ h => b h.1 h.2
  filter_upwards [o.mem_nhds m] with x y using fun z =>
    closure_mono e (o.inter_closure ⟨y,z⟩)

theorem Root.unblocked_step (g : Root D u E Y U T) (a : Layout D R E W)
    (f : Field D E) (t : sparse D T R E) (q : Graph.Thin T) (m : u ∈ D)
    (hit : ∀ i, u ∈ E i) (fin : J.Finite) (start : (Y ∩ J).Nonempty)
    (O : Set Z) (o : O ∈ 𝓝 u) :
    ∃ i ∈ J, ¬ Overlap U (E i) u ∧ ∃ G : Z ≃ₜ Z, Move O (E i) (G '' E i)
      (closure U ∪ closure (⋃₀ nearSides W U Y J i)) G ∧ u ∉ G '' E i := by
  obtain ⟨i,w,b,h⟩ := g.choose a f t q m hit fin start
  obtain ⟨ρ,p,v⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (f.op.mem_nhds m) (inter_mem o (near_closed h)))
  have s : ball u ρ ⊆ D := fun _ y => (v y).1
  have r : ball u ρ ⊆ O := fun _ y => (v y).2.1
  obtain ⟨B,z⟩ := b.port.disk isClosed_closure subset_closure q p
  obtain ⟨G,l⟩ := z.tight (f.comp i).isClosed (g.avoid a J i) (f.small i p s)
    ((inter_subset_inter Subset.rfl s).trans (g.cover a t J i))
  have c : Tip.Supported G u ρ := fun x n => (l.off x (not_lt.mpr n)).here
  have block : ¬ Overlap U (E i) u := by
    intro x
    obtain ⟨z,⟨j,y⟩,a'⟩ := ((mem_closure_iff_frequently.mp x).and_eventually (sector_le.mp h)).exists
    exact disjoint_left.mp (g.avoid a J i) y (a' j)
  refine ⟨i,w,block,G,⟨l.approx,(lift_ball l.approx p c).mono r,
    fun x n => l.off x (fun y => n (r y)),rfl,?_⟩,?_⟩
  · intro x y k
    by_cases e : x ∈ ball u ρ
    · exact (l.remain x y (k.elim ((v (c.stays e)).2.2) id)).2
    exact l.off x e
  intro n
  exact (l.fewer ⟨n,b.touch⟩).2 (mem_of_mem_nhds z.nb)

end
end Tame.Clear

end
