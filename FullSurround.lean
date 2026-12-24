module

public import GridSupport
public import AlternatingArc

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology Split
noncomputable section

def Surrounds (K : Knot) (A C : ℝ) (I : Set ℝ) : Prop :=
  ∀ H : Space →L[ℝ] ℝ, ‖H‖ = 1 → H (K.curve A) = H (K.curve C) →
    ∃ t ∈ I, H (K.curve t) < H (K.curve A)

theorem open_surrounds (K : Knot) (I : Set ℝ) :
    IsOpen {p : ℝ × ℝ | Surrounds K p.1 p.2 I} := by
  let E := Metric.sphere (0 : Space →L[ℝ] ℝ) 1
  let : CompactSpace E := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let X := (ℝ × ℝ) × ↥E
  let L (q : X) := q.2.val (K.curve q.1.1)
  let R (q : X) := q.2.val (K.curve q.1.2)
  have c : Continuous (fun q : X => q.2.val) := continuous_snd.subtype_val
  have cl : Continuous L := c.clm_apply (K.continuous.comp continuous_fst.fst)
  have cr : Continuous R := c.clm_apply (K.continuous.comp continuous_fst.snd)
  let Bad := {q : X | L q = R q} ∩ ⋂ t ∈ I, {q : X | L q ≤ q.2.val (K.curve t)}
  have cb : IsClosed Bad := (isClosed_eq cl cr).inter
    (isClosed_biInter fun t _ => isClosed_le cl (c.clm_apply continuous_const))
  have e : {p : ℝ × ℝ | Surrounds K p.1 p.2 I} = (Prod.fst '' Bad)ᶜ := by
    ext p
    constructor
    · rintro good ⟨⟨q,h⟩,⟨eq,no⟩,rfl⟩
      have hn : ‖h.val‖ = 1 := by simp [E]
      obtain ⟨t,ht,lt⟩ := good h.val hn eq
      exact (not_lt.mpr (mem_iInter₂.mp no t ht)) lt
    · intro no H hn eq
      by_contra! miss
      have he : H ∈ E := by simp [E,hn]
      exact no ⟨(p,⟨H,he⟩),⟨eq,mem_iInter₂.mpr miss⟩,rfl⟩
  rw [e]
  exact (isClosedMap_fst_of_compactSpace Bad cb).isOpen_compl

variable {τ w : ℝ} {K : Knot} {S : Set (FullBase τ)} {x : FullBase τ}
    {hw : 0 < w} {hs : w < 1/2}

theorem FullFamily.surrounds (R : FullFamily K hw hs S)
    (hx : x ∈ S) (reg : RegularTuple w S x) (i : Fin 6)
    {I : Set ℝ} (hi : I ∈ 𝓝 (orderedTimes hw hs x.1 x.2.1 x.2.2 i)) :
    Surrounds K (clock w x.1 0) (clock w x.1 2) I := by
  intro H hn eq
  have nz : H.toLinearMap ≠ 0 := by
    intro e
    have hz : H = 0 := ContinuousLinearMap.coe_injective e
    rw [hz,norm_zero] at hn
    exact zero_ne_one hn
  rw [clock_vertices,clock_vertices] at eq
  have plane := (R.complete x hx).forget.same_height
    (i := 0) (j := 2) (by decide) H.toLinearMap (d := H (vertices K w x.1 0)) rfl eq.symm
  by_contra miss
  apply R.no_support hx reg H.toLinearMap _ nz plane i
  exact Filter.eventually_of_mem hi fun t ht => not_lt.mp fun lt => miss ⟨t,ht,lt⟩

end
end Tame.Ray.Box

end
