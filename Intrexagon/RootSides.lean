module

public import Intrexagon.TerminalMoves

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

structure Root {ι : Type} (D : Set Z) (u : Z) (E : ι → Set Z) (Y : Set ι)
    (U T : Set Z) : Prop where
  side : Side U u
  holds : ∀ i ∈ Y, Disjoint (E i) U
  edge : ∀ i ∈ Y, (E i ∩ closure U) ∩ D ⊆ T

def nearSides {ι : Type} (W : ι → Set (Set Z)) (U : Set Z) (Y J : Set ι) (i : ι) :=
  {V : Set Z | (V ∈ W i ∧ opposite (opposite V) = V ∧ ∃ j ∈ J, opposite V ∈ W j) ∨ (i ∈ Y ∧ V = U)}

variable {ι : Type} {D U V T : Set Z} {u : Z} {J Y : Set ι} {R : ι → ι → Prop} {E : ι → Set Z}
  {W : ι → Set (Set Z)} {i j : ι}

theorem inter_side (a : Layout D R E W) (m : u ∈ D) (hit : ∀ i, u ∈ E i)
    (h : V ∈ W i) (y : opposite V ∈ W j) : Side V u := by
  have c : u ∈ closure V := not_not.mp (disjoint_left.mp (a.avoids j _ y) (hit j))
  exact (a.tight _ _ h _ m (hit i) c).1

theorem near_finite (a : Layout D R E W) (U : Set Z) (Y J : Set ι) (i : ι) :
    (nearSides W U Y J i).Finite :=
  ((a.finite i).insert U).subset fun _ h => h.elim (fun m => Or.inr m.1) (fun m => Or.inl m.2)

theorem near_flip (p : i ∈ J) (v : V ∈ nearSides W U Y J i) :
    V = U ∨ ∃ j ∈ J, opposite V ∈ nearSides W U Y J j := by
  rcases v with ⟨h,e,j,m,b⟩|⟨_,z⟩
  · exact Or.inr ⟨j,m,Or.inl ⟨b,by rw [e],i,p,by rw [e]; exact h⟩⟩
  exact Or.inl z

theorem Root.valid (g : Root D u E Y U T) (a : Layout D R E W) (m : u ∈ D)
    (hit : ∀ i, u ∈ E i) (v : V ∈ nearSides W U Y J i) : Side V u := by
  rcases v with ⟨h,_,j,_,w⟩|⟨_,rfl⟩
  · exact inter_side a m hit h w
  exact g.side

theorem Root.avoid (g : Root D u E Y U T) (a : Layout D R E W) (J : Set ι) (i : ι) :
    Disjoint (E i) (⋃₀ nearSides W U Y J i) := by
  apply disjoint_sUnion_right.mpr
  rintro V (h|⟨j,rfl⟩)
  · exact a.avoids i V h.1
  exact g.holds i j

theorem Root.cover (g : Root D u E Y U T) (a : Layout D R E W)
    (t : sparse D T R E) (J : Set ι) (i : ι) :
    (E i ∩ closure (⋃₀ nearSides W U Y J i)) ∩ D ⊆ T := by
  rw [(near_finite a U Y J i).closure_sUnion]
  rintro x ⟨⟨y,z⟩,m⟩
  obtain ⟨V,⟨v,_⟩|⟨p,rfl⟩,w⟩ := mem_iUnion₂.mp z
  · exact a.cover t i ⟨⟨y,closure_mono (subset_sUnion_of_mem v) w⟩,m⟩
  exact g.edge _ p ⟨⟨y,w⟩,m⟩

end
end Tame.Clear

end
