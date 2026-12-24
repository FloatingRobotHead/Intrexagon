module
public import PerturbDisk
public import FaceTests

@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
    {a : T → X} {U : Set X} {q : X → R3} {D : Upstairs p a U}

structure Mesh (q : X → R3) (D : Upstairs p a U) where
  V : Type
  [finite : Fintype V]
  K : Tower.Complex V
  dim : ∀ x ∈ K.points, ({i | x i ≠ 0} : Set V).ncard ≤ 3
  coord : StandardDisk ≃ₜ ↥K.points
  v : V → R3
  linear : ∀ z, q (D.shadow z) = affine v (coord z)
  W : Set V
  b : ℝ
  c : ℝ
  lt : b < c
  small : c < 1
  clear : ∀ z w : StandardDisk, b ≤ ‖z.val‖ → D.shadow z = D.shadow w → z = w
  fixed : ∀ z : StandardDisk, c < ‖z.val‖ → ∀ i ∈ W, (coord z).val i = 0
  free : ∀ z : StandardDisk, ‖z.val‖ < b → ∀ i, (coord z).val i ≠ 0 → i ∈ W

attribute [instance] Mesh.finite

namespace Mesh
variable (M : Mesh q D)

def Protected (E : Upstairs p a U) : Prop :=
  ∀ z w : StandardDisk, M.b ≤ ‖z.val‖ → E.shadow z = E.shadow w → z = w

omit [T2Space X] in

theorem position (two : p.Two) (cq : Continuous q) (loc : IsLocallyInjective q)
    (home : IsLocalHomeomorphOn q U) (op : IsOpen U) :
    ∃ E : Upstairs p a U, M.Protected E ∧
      ∃ v, Generic M.W v ∧ ∀ z, q (E.shadow z) = affine v (M.coord z) := by
  letI : CompactSpace ↥M.K.points := isCompact_iff_compactSpace.mp M.K.compact
  let f : C(↥M.K.points,p.E) := ⟨D.d ∘ M.coord.symm,D.emb.continuous.comp M.coord.symm.continuous⟩
  let back := fun g : C(↥M.K.points,p.E) => g.comp (⟨M.coord,M.coord.continuous⟩ : C(StandardDisk,↥M.K.points))
  have cb : Continuous back := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.comp (continuous_fst.prodMk (M.coord.continuous.comp continuous_snd))
  have bf : back f = ⟨D.d,D.emb.continuous⟩ := by
    apply ContinuousMap.ext
    intro z
    exact congrArg D.d (M.coord.symm_apply_apply z)
  obtain ⟨G,oG,hG,safe⟩ := clear_near two D M.clear
  have nb : f ∈ back ⁻¹' G := by rwa [mem_preimage,bf]
  let B := {x : ↥M.K.points | ‖(M.coord.symm x).val‖ ≤ M.c}
  have compact : IsCompact B :=
    (isClosed_le M.coord.symm.continuous.subtype_val.norm continuous_const).isCompact
  have inside : MapsTo f B (p.q ⁻¹' U) :=
    fun _ hx => D.inside _ (lt_of_le_of_lt hx M.small)
  have fixed (x : ↥M.K.points) (hx : x ∉ B) : ∀ i ∈ M.W, x.val i = 0 := by
    have t := M.fixed (M.coord.symm x) (lt_of_not_ge hx)
    rwa [M.coord.apply_symm_apply] at t
  have aff (x : ↥M.K.points) : (q ∘ p.q) (f x) = affine M.v x := by
    have t := M.linear (M.coord.symm x)
    rwa [M.coord.apply_symm_apply] at t
  have proj : IsLocalHomeomorphOn p.q (p.q ⁻¹' U) :=
    fun x _ => p.cov.isLocalHomeomorph x
  have li := local_comp p.cov.continuous p.cov.isLocalHomeomorph.isLocallyInjective loc
  obtain ⟨g,gg,eg,eq,into,r,gen,affg⟩ :=
    perturb_embedding (cq.comp p.cov.continuous) li
      (home.comp proj (fun _ h => h)) (op.preimage p.cov.continuous)
      f (D.emb.injective.comp M.coord.symm.injective) M.v aff compact inside fixed
      (oG.preimage cb) nb
  have keep (z : StandardDisk) (hz : M.c < ‖z.val‖) : back g z = D.d z := by
    have h : M.coord z ∉ B := by
      change ¬ ‖(M.coord.symm (M.coord z)).val‖ ≤ M.c
      rwa [M.coord.symm_apply_apply,not_le]
    exact (eq h).trans (congrArg D.d (M.coord.symm_apply_apply z))
  have emb : IsClosedEmbedding (back g) :=
    (back g).continuous.isClosedEmbedding (eg.injective.comp M.coord.injective)
  have bd (s) : p.q (back g (diskBoundary s)) = a s := by
    rw [keep,D.edge]
    simpa [diskBoundary,diskPoint_norm] using M.small
  have od (z : StandardDisk) (hz : ‖z.val‖ < 1) : p.q (back g z) ∈ U := by
    rcases le_or_gt ‖z.val‖ M.c with le|lt
    · have h : M.coord z ∈ B := by
        change ‖(M.coord.symm (M.coord z)).val‖ ≤ M.c
        rwa [M.coord.symm_apply_apply]
      exact into h
    rw [keep _ lt]
    exact D.inside z hz
  let E : Upstairs p a U := ⟨back g,emb,bd,od⟩
  exact ⟨E,safe _ gg emb.injective,r,gen,fun z => affg (M.coord z)⟩

end Mesh
end
end WeakSakuma.Position
end
