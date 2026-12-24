module
public import Intrexagon.PolyBranch

@[expose] public section
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma
noncomputable section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {U : Set X} {f : X → Y} {x : X} {A : Set (X →ᵃ[ℝ] Y)}

theorem left_of_affine (a : X →ᵃ[ℝ] Y) (inj : Injective a) :
    ∃ b : Y →ᵃ[ℝ] X, LeftInverse b a := by
  obtain ⟨l,e⟩ := a.linear.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (a.linear_injective_iff.mpr inj))
  refine ⟨l.toAffineMap.comp (AffineMap.id ℝ _ - AffineMap.const ℝ _ (a 0)),fun x => ?_⟩
  change l (a x - a 0) = x
  have s : a x = a.linear x + a 0 := congrFun a.decomp _
  rw [s,add_sub_cancel_right]
  exact DFunLike.congr_fun e x

theorem invertible_at [FiniteDimensional ℝ X] (c : ContinuousOn f U) (i : InjOn f U)
    (d : U ⊆ closure (interior U)) (fin : A.Finite) (w : ∀ x ∈ U, ∃ a ∈ A, f x = a x)
    (x) (m : x ∈ U) : ∃ a ∈ A, Injective a ∧ f x = a x := by
  obtain ⟨O,b,o,t⟩ := _root_.mem_nhds_iff.mp (active c m fin)
  have e := mem_closure_iff.mp (d m) O o t
  obtain ⟨a,l,V,j,g,⟨y,h⟩,v⟩ := branch_of_finite
    (c.mono (inter_subset_right.trans interior_subset)) (o.inter isOpen_interior)
      e fin (fun z u => w z (interior_subset u.2))
  have s : V ⊆ U := j.trans (inter_subset_right.trans interior_subset)
  refine ⟨a,l,affine_inj ?_ (g.mem_nhds h),b (j h).1 a l (s h) (v h)⟩
  intro u r z q eq
  exact i (s r) (s q) ((v r).trans (eq.trans (v q).symm))

theorem inverse [FiniteDimensional ℝ X] (p : Form U f) (c : ContinuousOn f U)
    (i : InjOn f U) (d : U ⊆ closure (interior U)) : Writes U f id := by
  obtain ⟨S,a,t⟩ := p
  let B := {b ∈ S | Injective b}
  have b : B.Finite := a.sep _
  choose g h using fun v : B => left_of_affine v.val v.property.2
  have := b.fintype
  refine ⟨range g,finite_range g,?_⟩
  intro x m
  obtain ⟨k,u,w,z⟩ := invertible_at c i d a t x m
  let v : B := ⟨k,u,w⟩
  exact ⟨_,mem_range_self v,by rw [z]; exact (h v x).symm⟩

theorem inverse_convex [FiniteDimensional ℝ X] (p : Form U f) (c : ContinuousOn f U)
    (i : InjOn f U) (d : Convex ℝ U) (m : (interior U).Nonempty) :
    Writes U f id :=
  inverse p c i (by rw [d.closure_interior_eq_closure_of_nonempty_interior m]; exact subset_closure)

theorem inverse_map {ι : Type*} {S : Set ι} {x : ι → X} {y : ι → Y}
    (w : Writes S y x) {k : Y → X} (e : ∀ i ∈ S, k (y i) = x i) :
    Form (y '' S) k := by
  obtain ⟨B,b,t⟩ := w
  refine ⟨B,b,?_⟩
  rintro _ ⟨i,m,rfl⟩
  rw [e i m]
  exact t i m

end
end Tame.Poly
end
