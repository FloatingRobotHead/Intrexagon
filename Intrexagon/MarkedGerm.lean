module

public import Intrexagon.MarkedControl

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section
universe u
variable {U V W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {F : ℕ → U ≃ₜ V}

def Marked (f : U ≃ₜ V) : Prop :=
  ∀ A : Set U, A.Finite → A.Nonempty → ∀ D : Set U, IsOpen D → A ⊆ D →
    ∀ K : Set U, IsCompact K → ∀ O, IsOpen O → CheckGraph f K A O →
    ∀ Q ∈ 𝓝 f,
      ∃ (P : U ≃ₜ V) (E : U ≃ₜ U), Both P ∧ Made E ∧ P ∈ Q ∧
        EqOn E id Dᶜ ∧ CheckGraph (E.trans P) K A O ∧ EqOn (E.trans P) f A

theorem Both.marked (h : Both f) : Marked f := by
  intro A _ _ D _ _ K _ O _ s Q q
  exact ⟨f,Homeomorph.refl _,h,made_refl _,mem_of_mem_nhds q,
    fun _ _ => rfl,s,fun _ _ => rfl⟩

omit [NormedSpace ℝ U] in
theorem fixed_outside {E : U ≃ₜ U} {D : Set U} (z : EqOn E id Dᶜ) : MapsTo E D D := by
  intro x m
  by_contra t
  have h : E x = x := E.injective (show E (E x) = E x from z t)
  exact t (h.symm ▸ m)

variable [ProperSpace U] [ProperSpace V]

theorem Marked.trans (h : Marked f) (k : Marked g) : Marked (f.trans g) := by
  intro A m ne D o i K ck O op check Q q
  have a : Tendsto (fun p => Homeomorph.trans p g) (𝓝 f) (𝓝 (f.trans g)) :=
    hcomp tendsto_id (hconst g)
  let O' := (fun p : U × V => (p.1,g p.2)) ⁻¹' O
  have o' : IsOpen O' := op.preimage (continuous_fst.prodMk (g.continuous.comp continuous_snd))
  have c' : CheckGraph f K A O' := check
  obtain ⟨P,E,b,c,p,z,eq,l⟩ := h A m ne D o i K ck _ o' c' _
    (a (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr q)))
  let J := E.trans P
  have ins : J '' A ⊆ P '' D :=
    image_subset_iff.mpr fun _ h => mem_image_of_mem P (fixed_outside z (i h))
  have t : Tendsto (fun u => P.trans u) (𝓝 g) (𝓝 (P.trans g)) := hcomp (hconst P) tendsto_id
  let O'' := (fun p : V × W => (J.symm p.1,p.2)) ⁻¹' O
  have o'' : IsOpen O'' := op.preimage ((J.symm.continuous.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨S,T,d,j,w,y,jj,bg⟩ := k _ (m.image J) (ne.image J) _ (P.isOpenMap D o) ins
    _ (ck.image J.continuous) _ o'' (check_pull.mpr eq) _ (t (mem_interior_iff_mem_nhds.mp p))
  have cancel : (E.trans ((P.trans T).trans P.symm)).trans (P.trans S) = J.trans (T.trans S) := by
    ext x
    exact congrArg S (P.apply_symm_apply (T (J x)))
  refine ⟨P.trans S,E.trans ((P.trans T).trans P.symm),b.trans d,
    c.trans ((b.made.trans j).trans b.made.symm),w,?_,?_,?_⟩
  · intro x xD
    have m : P x ∈ (P '' D)ᶜ := fun h => xD (P.injective.mem_set_image.mp h)
    change P.symm (T (P (E x))) = x
    rw [show E x = x from z xD,show T (P x) = P x from y m,P.symm_apply_apply]
  · rw [cancel]
    exact check_pull.mp jj
  rw [cancel]
  intro x hx
  exact (bg (mem_image_of_mem J hx)).trans (congrArg g (l hx))

end
end Tame.PL

end
