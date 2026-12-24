module
public import SheetCoordinates
public import TerminalCells

@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section

theorem FlatCover.with_graph {X J : Type} [Fintype J] {n : ℕ} {f : X → R3}
    {g : X → J → ℝ} {A : Set (R3 →ᵃ[ℝ] (J → ℝ))} (h : FlatCover (range f) n)
    (fin : A.Finite) (sel : ∀ x, ∃ a ∈ A, g x = a (f x)) :
    FlatCover (range (fun x => (f x,g x))) n := by
  have w : Tame.Poly.Writes univ f g := ⟨A,fin,fun x _ => sel x⟩
  rw [← image_univ] at h ⊢
  exact h.select_affine ((Tame.Poly.Writes.ident univ f).prod w)

theorem lift_flat {f : StandardDisk → R3} (cf : Continuous f) (loc : IsLocallyInjective f)
    (planes : FlatCover (range f) 2) (lines : FlatCover (range (f ∘ diskBoundary)) 1) :
    ∃ (J : Type) (_ : Fintype J) (g : StandardDisk → J → ℝ),
      IsEmbedding (fun x => (f x,g x)) ∧ FlatCover (range (fun x => (f x,g x))) 2 ∧
      FlatCover (range ((fun x => (f x,g x)) ∘ diskBoundary)) 1 := by
  obtain ⟨J,inst,g,emb,A,fin,sel⟩ := sheet_coordinates cf loc
  exact ⟨J,inst,g,emb,planes.with_graph fin sel,
    lines.with_graph (g := g ∘ diskBoundary) fin (fun s => sel (diskBoundary s))⟩

end
end WeakSakuma
end
