module

public import ConeLimit
public import StrongReachDef

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

theorem survives_universal (reg : D.Regular) {b : D.B} (h : D.survives b)
    {P : Set Space} (A : PlaneEquation P)
    (all : ∀ z : D.S, D.base z ∈ connectedComponent b →
      (∀ i, K.curve (timesOf D.hw D.hs z.val i) ∈ P) ∧
        SparseSix K (timesOf D.hw D.hs z.val) P) :
    D.Universal b P A := by
  refine ⟨all,?_⟩
  intro g cg
  letI : CompactSpace D.B := isCompact_iff_compactSpace.mp D.bcompact
  letI : CompactSpace (connectedComponent b) :=
    isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let X := ↥(connectedComponent b) × Station K
  let incl : X → FourPoints × ℝ := fun z => (z.1.val.val,z.2.val)
  have ci : Continuous incl :=
    continuous_fst.subtype_val.subtype_val.prodMk continuous_snd.subtype_val
  have emb := ci.isClosedEmbedding (fun _ _ e =>
    Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.fst e))) (Subtype.ext (congrArg Prod.snd e)))
  choose u eq using fun i => (⟨g i,cg i⟩ : C(X,ℝ)).exists_extension' emb
  let F : Field := fun i q => (D.scale i q.1 q.2 * u i q) • A.n
  have cf (i) : Continuous (F i) :=
    ((D.scale_cont i).mul (u i).continuous).smul continuous_const
  obtain ⟨x,hx,near⟩ := h ⟨F,cf⟩
  change x.val ∈ closure {z | ∃ a : ℝ, 0 < a ∧ z ∈ D.shifted F a} at near
  obtain ⟨z,hz,tz⟩ := mem_closure_iff_seq_limit.mp near
  choose a pos hit using hz
  obtain ⟨on,sp⟩ := all x hx
  have cone := D.cone_of_shifted F cf A (reg.real _ x.property)
    (reg.interior _ x.property) on sp pos tz hit
  have key (i : Bool) :
      A.H (F i ((D.base x).val,D.value i x.val)) / D.distAt i x.val =
        g i (⟨D.base x,hx⟩,D.stationOf i x) := by
    rw [← show u i ((D.base x).val,D.value i x.val) =
      g i (⟨D.base x,hx⟩,D.stationOf i x) from congrFun (eq i) (⟨D.base x,hx⟩,D.stationOf i x)]
    simp only [F,map_smul,smul_eq_mul,A.normalized,mul_one]
    exact mul_div_cancel_left₀ _ (D.distAt_ne i x.property)
  refine ⟨x,hx,?_⟩
  rw [← key,← key]
  exact cone

end
end Tame.Ray.Box.ConeTest

end
