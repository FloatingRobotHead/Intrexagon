module
public import ConvexPair

@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
noncomputable section
open scoped Classical
variable {V X : Type} [Fintype V] {K : Tower.Complex V} {S T : Finset V}

variable [TopologicalSpace X] [T2Space X]

theorem whole_pair (e : StandardDisk ≃ₜ ↥K.points) {g : StandardDisk → X} {q : X → R3}
    (v : V → R3) (cg : Continuous g) (lg : IsLocallyInjective g) (loc : IsLocallyInjective q)
    (linear : ∀ z, q (g z) = affine v (e z)) (s : present K S) (t : present K T)
    {z w : StandardDisk} (ne : z ≠ w) (same : g z = g w)
    (hit : pairCoords e (z,w) ∈ facePair K v S T) :
    Disjoint S T ∧ facePair K v S T ⊆ doubleCoords e g := by
  let A := facePair K v S T
  let : PreconnectedSpace ↥A := isPreconnected_iff_preconnectedSpace.mp
    (facePair_convex v s t).isPreconnected
  let a : ↥A → StandardDisk := fun p => e.symm ⟨p.val.1,p.property.1.1⟩
  let b : ↥A → StandardDisk := fun p => e.symm ⟨p.val.2,p.property.2.1.1⟩
  have ca : Continuous a := e.symm.continuous.comp (continuous_subtype_val.fst.subtype_mk _)
  have cb : Continuous b := e.symm.continuous.comp (continuous_subtype_val.snd.subtype_mk _)
  have eq : q ∘ (g ∘ a) = q ∘ (g ∘ b) := by
    funext p
    simp only [comp_apply,a,b,linear,e.apply_symm_apply]
    exact p.property.2.2
  let y : ↥A := ⟨_,hit⟩
  have start : g (a y) = g (b y) := by
    change g (e.symm (e z)) = g (e.symm (e w))
    simpa
  have lifts := (T2Space.isSeparatedMap q).eq_of_comp_eq loc (cg.comp ca) (cg.comp cb) eq y start
  have diff (p : ↥A) : a p ≠ b p := by
    intro h
    have e' : e.symm (e z) = e.symm (e w) :=
      congrFun ((T2Space.isSeparatedMap g).eq_of_comp_eq lg ca cb lifts p h) y
    exact ne (by simpa using e')
  constructor
  · exact Finset.disjoint_left.mpr fun i hi hj =>
      diff ⟨(Tower.Complex.vertex i,Tower.Complex.vertex i),unit_core s hi,unit_core t hj,rfl⟩ rfl
  intro p hp
  let u : ↥A := ⟨p,hp⟩
  refine ⟨(a u,b u),⟨diff u,congrFun lifts u⟩,?_⟩
  simp only [pairCoords,a,b,e.apply_symm_apply]
  rfl

end
end WeakSakuma.Position
end
