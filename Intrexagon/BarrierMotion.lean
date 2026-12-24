module

public import Intrexagon.AccessPatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

structure Window (U X T B D : Set Z) (u : Z) : Prop where
  cx : IsClosed X
  side : U ⊆ X
  bd : Bornology.IsBounded D
  out : IsConnected Dᶜ
  op : IsOpen D
  compact : IsCompact B
  conn : IsConnected B
  nb : B ∈ 𝓝 u
  clean : Disjoint (frontier B) T
  gate : ∃ S, IsPathConnected S ∧ S ⊆ D ∩ U ∧ u ∈ closure S ∧
    B ⊆ D ∩ {y | y ∈ X → y ∈ closure S}

variable {U X T B D S : Set Z} {u : Z}

def Port (U X : Set Z) (u : Z) :=
  ∀ D ∈ 𝓝 u, ∃ S : Set Z, IsPathConnected S ∧ S ⊆ D ∩ U ∧
    u ∈ closure S ∧ ∀ᶠ y in 𝓝 u, y ∈ X → y ∈ closure S

theorem Port.window (h : Port U X u) (cx : IsClosed X) (sub : U ⊆ X)
    (t : Graph.Thin T) (bd : Bornology.IsBounded D) (out : IsConnected Dᶜ) (op : IsOpen D)
    (m : u ∈ D) : ∃ B, Window U X T B D u := by
  obtain ⟨S,k,z,p,q⟩ := h D (op.mem_nhds m)
  obtain ⟨B,cb,b,n,i,x⟩ := blank (O := D ∩ {y | y ∈ X → y ∈ closure S})
    t (inter_mem (op.mem_nhds m) q)
  exact ⟨B,cx,sub,bd,out,op,cb,b,n,x,S,k,z,p,i⟩

theorem Port.disk (h : Port U X u) (cx : IsClosed X) (sub : U ⊆ X)
    (t : Graph.Thin T) {ρ : ℝ} (pos : 0 < ρ) :
    ∃ B, Window U X T B (ball u ρ) u :=
  h.window cx sub t isBounded_ball (square_exterior u pos) isOpen_ball (mem_ball_self pos)

end
end Tame.Engulf

end
