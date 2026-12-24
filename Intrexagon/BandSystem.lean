module

public import Intrexagon.BandWindow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

structure Layout {ι : Type*} (D : Set Z) (R : ι → ι → Prop) (E : ι → Set Z)
    (W : ι → Set (Set Z)) : Prop where
  finite : ∀ i, (W i).Finite
  avoids : ∀ i, ∀ V ∈ W i, Disjoint (E i) V
  facing : ∀ i j, R i j → ∃ V ∈ W i, opposite V ∈ W j ∧ closure (opposite V) = Vᶜ
  tight : ∀ i, ∀ V ∈ W i, ∀ x ∈ D, x ∈ E i → x ∈ closure V →
    Side V x ∧ ∃ j, R i j ∧ x ∈ E j ∧ opposite V ∈ W j ∧ x ∈ closure (opposite V)

structure Field {ι : Type*} (D : Set Z) (E : ι → Set Z) : Prop where
  op : IsOpen D
  comp : ∀ i, IsCompact (E i)
  attached : ∃ L, D ⊆ L ∧ Bornology.IsBounded L ∧ ∀ i, IsConnected (E i ∪ Lᶜ)

def active {ι : Type*} (R : ι → ι → Prop) (E : ι → Set Z) (x : Z) :=
  {i | x ∈ E i ∧ ∃ j, R i j ∧ x ∈ E j}

def sparse {ι : Type*} (D T : Set Z) (R : ι → ι → Prop) (E : ι → Set Z) :=
  ∀ x ∈ D, (active R E x).Nonempty → x ∈ T

def contacts {ι : Type*} (E : ι → Set Z) (W : ι → Set (Set Z)) (u : Z) (i : ι) :=
  {V ∈ W i | u ∈ E i ∧ u ∈ closure V}

variable {ι : Type*} {R : ι → ι → Prop} {D T V B : Set Z} {u : Z} {E : ι → Set Z}
  {W : ι → Set (Set Z)} {i j : ι}

theorem Layout.fin (a : Layout D R E W) (u : Z) (i : ι) : (contacts E W u i).Finite :=
  (a.finite _).subset (fun _ m => m.1)

theorem Layout.present (a : Layout D R E W) (m : u ∈ D) :
    i ∈ active R E u ↔ (contacts E W u i).Nonempty := by
  constructor
  · rintro ⟨h,j,r,z⟩
    obtain ⟨V,v,o,_⟩ := a.facing _ _ r
    exact ⟨V,v,h,not_not.mp (disjoint_left.mp (a.avoids j _ o) z)⟩
  rintro ⟨V,v,h,z⟩
  obtain ⟨j,r,x,_⟩ := (a.tight i _ v _ m h z).2
  exact ⟨h,j,r,x⟩

theorem Layout.sides (a : Layout D R E W) (m : u ∈ D) (h : V ∈ contacts E W u i) :
    Side V u ∧ opposite V ∈ ⋃ j, contacts E W u j := by
  obtain ⟨s,j,_,z,q,b⟩ := a.tight i _ h.1 _ m h.2.1 h.2.2
  exact ⟨s,mem_iUnion.mpr ⟨j,q,z,b⟩⟩

theorem Layout.cover (a : Layout D R E W) (t : sparse D T R E) (i : ι) :
    (E i ∩ closure (⋃₀ W i)) ∩ D ⊆ T := by
  rw [(a.finite i).closure_sUnion]
  rintro x ⟨⟨h,k⟩,m⟩
  obtain ⟨V,p,b⟩ := mem_iUnion₂.mp k
  exact t x m ⟨i,(a.present m).mpr ⟨V,p,h,b⟩⟩

theorem Field.upper [Finite ι] (a : Field D E) (u : Z) (R : ι → ι → Prop) :
    ∀ᶠ x in 𝓝 u, active R E x ⊆ active R E u := by
  have h : ∀ᶠ x in 𝓝 u, ∀ i, x ∈ E i → u ∈ E i := by
    apply eventually_all.mpr
    intro i
    by_cases m : u ∈ E i
    · exact Eventually.of_forall fun _ _ => m
    filter_upwards [(a.comp i).isClosed.isOpen_compl.mem_nhds m] with x n using
      fun z => (n z).elim
  filter_upwards [h] with x e
  rintro i ⟨v,j,r,w⟩
  exact ⟨e _ v,j,r,e _ w⟩

theorem Field.small (a : Field D E) (i : ι) {ρ : ℝ} (p : 0 < ρ) (s : ball u ρ ⊆ D) :
    IsConnected (E i ∪ (ball u ρ)ᶜ) := by
  obtain ⟨L,h,b,x⟩ := a.attached
  obtain ⟨r,z,y⟩ := b.subset_ball_lt 0 (0 : Z)
  have d : (Lᶜ).Nonempty := (square_exterior _ z).nonempty.mono (compl_subset_compl.mpr y)
  have l : Lᶜ ⊆ (ball u ρ)ᶜ := compl_subset_compl.mpr (s.trans h)
  have t := IsConnected.union (d.mono (subset_inter (subset_union_right (s := E i)) l))
    (x i) (square_exterior u p)
  rwa [union_assoc,union_eq_self_of_subset_left l] at t

theorem Field.restrict (a : Field D E) (s : B ⊆ D) (o : IsOpen B) : Field B E := by
  obtain ⟨L,h,b,x⟩ := a.attached
  exact ⟨o,a.comp,L,s.trans h,b,x⟩

theorem Layout.eligible [Finite ι] (a : Layout D R E W) (f : Field D E)
    (q : Graph.Thin T) (t : sparse D T R E) (m : u ∈ D)
    (n : (active R E u).Nonempty) :
    ∃ i ∈ active R E u, ∀ ρ > 0, ∃ B, Window (⋃₀ contacts E W u i)
      (closure (⋃₀ contacts E W u i)) T B (ball u ρ) u := by
  let s := ⋃ i, contacts E W u i
  have fin : s.Finite := finite_iUnion (a.fin u)
  have nz : s.Nonempty := by
    obtain ⟨i,h⟩ := n
    exact ((a.present m).mp h).mono (subset_iUnion _ i)
  have freq (i : ι) (h : (contacts E W u i).Nonempty) :
      ∃ᶠ x in 𝓝 u, x ∈ opposite (⋃₀ contacts E W u i) := by
    have x := (a.present m).mpr h
    obtain ⟨r,z,y⟩ := Metric.mem_nhds_iff.mp (f.op.mem_nhds m)
    apply escapes q x.1 (mem_ball_self z) isOpen_ball (f.small i z y)
      (square_exterior u z).nonempty
    exact Subset.trans (inter_subset_inter
      (inter_subset_inter Subset.rfl (closure_mono (sUnion_mono (fun _ z => z.1))))
      y) (a.cover t i)
  obtain ⟨i,h,z⟩ := free_window fin nz (fun _ k => mem_iUnion.mp k) (a.fin u)
    (fun _ _ v => a.sides m v) q freq
  exact ⟨i,(a.present m).mpr h,z⟩

theorem Layout.buffer (a : Layout D R E W) (h : u ∈ E i) :
    ∀ᶠ x in 𝓝 u, ∀ V ∈ W i, x ∈ closure V → V ∈ contacts E W u i := by
  apply (eventually_all_finite (a.finite i)).mpr
  intro V v
  by_cases y : u ∈ closure V
  · exact Eventually.of_forall fun _ _ => ⟨v,h,y⟩
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds y] with x e using fun z => (e z).elim

end
end Tame.Clear

end
