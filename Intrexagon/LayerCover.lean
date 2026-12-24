module

public import Intrexagon.DirectRules

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def SmallSet (D : Set Z) (ε : ℝ) := ∀ x ∈ D, ∀ y ∈ D, dist x y < ε

variable {X U V D K : Set Z} {x : Z} {δ : ℝ} {P : Set Z → Prop}

theorem SmallSet.mono (h : SmallSet D δ) (s : K ⊆ D) : SmallSet K δ :=
  fun x a y b => h x (s a) y (s b)

theorem small_ball (x : Z) (_p : 0 < δ) : SmallSet (ball x (δ/2)) δ := by
  intro y a z b
  have k := (dist_triangle y x z).trans_lt
    (add_lt_add (mem_ball.mp a) ((dist_comm x z).trans_lt (mem_ball.mp b)))
  rwa [add_halves] at k

theorem clopen_part (c : IsCompact X) (q : IsTotallyDisconnected X)
    (a : IsOpen V) (m : x ∈ X) (z : x ∈ V) :
    ∃ B : Set X, IsClopen B ∧ (⟨x,m⟩ : X) ∈ B ∧ B ⊆ Subtype.val ⁻¹' V := by
  let := isCompact_iff_compactSpace.mp c
  let _ := totallyDisconnectedSpace_subtype_iff.mpr q
  exact exists_isClopen_mem_of_isOpen (a.preimage continuous_subtype_val) z

def Offers (X U : Set Z) (P : Set Z → Prop) :=
  ∀ x ∈ X ∩ U, ∃ V ∈ 𝓝 x, ∀ D, IsOpen D → D ⊆ V → P D

theorem Offers.choose (a : Offers X U P) (o : IsOpen U) (m : x ∈ X ∩ U) (p : 0 < δ) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ SmallSet V δ ∧ ∀ D, IsOpen D → D ⊆ V → P D := by
  obtain ⟨W,h,w⟩ := a _ m
  obtain ⟨V,d,v,u⟩ := _root_.mem_nhds_iff.mp
    (inter_mem h (inter_mem (o.mem_nhds m.2) (ball_mem_nhds x (half_pos p))))
  exact ⟨V,v,u,fun _ y => (d y).2.1,(small_ball x p).mono (fun _ y => (d y).2.2),
    fun D z s => w D z (fun _ y => (d (s y)).1)⟩

end
end Tame.Clear

end
