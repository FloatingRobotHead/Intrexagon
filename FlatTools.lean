module
public import TerminalCells
@[expose] public section
namespace WeakSakuma
open Set
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set E} {n : ℕ}

theorem FlatCover.of_form {U : Set (ℝ × ℝ)} {g : ℝ × ℝ → E} (h : Tame.Poly.Form U g) :
    FlatCover (g '' U) 2 := by
  obtain ⟨A,fin,pieces⟩ := h
  refine ⟨(fun a => AffineSubspace.map a ⊤) '' A,fin.image _,?_,?_⟩
  · rintro _ ⟨a,_,rfl⟩
    rw [AffineSubspace.map_direction,AffineSubspace.direction_top,Submodule.map_top]
    simpa [Module.finrank_prod] using a.linear.finrank_range_le
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha,e⟩ := pieces x hx
  exact ⟨_,mem_image_of_mem _ ha,x,by simp,e.symm⟩

theorem FlatCover.mono (h : FlatCover S n) (s : T ⊆ S) : FlatCover T n := by
  obtain ⟨A,f,b,c⟩ := h
  exact ⟨A,f,b,fun x hx => c x (s hx)⟩

theorem FlatCover.union (h : FlatCover S n) (g : FlatCover T n) : FlatCover (S ∪ T) n := by
  obtain ⟨A,f,b,c⟩ := h
  obtain ⟨B,e,d,k⟩ := g
  refine ⟨A ∪ B,f.union e,fun a ha => ha.elim (b a) (d a),?_⟩
  intro x hx
  rcases hx with hx|hx
  · obtain ⟨a,m,p⟩ := c x hx
    exact ⟨a,.inl m,p⟩
  obtain ⟨a,m,p⟩ := k x hx
  exact ⟨a,.inr m,p⟩

theorem flatCover_iUnion {ι : Type} [Finite ι] {s : ι → Set E}
    (h : ∀ i, FlatCover (s i) n) : FlatCover (⋃ i, s i) n := by
  unfold FlatCover at h
  choose A f b c using h
  refine ⟨⋃ i, A i,finite_iUnion f,?_,?_⟩
  · intro a ha
    obtain ⟨i,m⟩ := mem_iUnion.mp ha
    exact b i a m
  intro x hx
  obtain ⟨i,m⟩ := mem_iUnion.mp hx
  obtain ⟨a,r,p⟩ := c i x m
  exact ⟨a,mem_iUnion.mpr ⟨i,r⟩,p⟩

end
end WeakSakuma
end
