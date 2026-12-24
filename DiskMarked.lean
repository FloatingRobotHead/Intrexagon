module
public import FlatDisk
public import FlatTriangles
public import StarChart
public import PLFace

@[expose] public section
namespace WeakSakuma
open Tame.Poly Set Topology Function Radial Terminal
noncomputable section

theorem disk_marked {γ : T → StandardDisk} {f : StandardDisk → R3} (cf : IsEmbedding f)
    (pl : FlatCover (range f) 2) (bd : FlatCover (range (f ∘ diskBoundary)) 1)
    (lines : FiniteHulls (range (f ∘ γ)) 2) :
    ∃ (D : FlatLoop γ) (v : D.V → R3),
      ∀ x : ↥D.K.points, f (D.e x) = ∑ i, x.val i • v i := by
  obtain ⟨I,_,B,r⟩ := Position.disk_cells cf pl bd
  obtain ⟨J,_,A,reg,mark,_⟩ := B.mark_hulls lines
  rw [range_comp] at lines mark
  obtain ⟨e,eq,curve,dim⟩ := A.marked_curve cf (reg.trans r) lines mark
  exact ⟨⟨A.V,A.K,e,A.vertex_used,curve,dim⟩,A.center,eq⟩

theorem Tower.Complex.chart_form {V X : Type} [Fintype V] [TopologicalSpace X]
    (K : Tower.Complex V) (e : ↥K.points ≃ₜ X) {f : X → R3} {v : V → R3}
    (lin : ∀ x : ↥K.points, f (e x) = ∑ i, x.val i • v i)
    [DecidableEq V] {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (x : X) (hx : ∀ i ∈ ({a,b,c} : Set V), 0 < (e.symm x).val i) :
    ∃ t : Simplicial.Chart (fun y => {i | 0 < (e.symm y).val i}) a b c,
      SimplexForm (f ∘ t.f) := by
  obtain ⟨t,coords⟩ := K.star_coordinates e ab ac bc x hx
  let d (z : Plane) : R3 := (1-(z.1+z.2)) • v a + z.1 • v b + z.2 • v c
  refine ⟨t,d,?_,?_⟩
  · have x := Writes.ident slab id
    exact ((((Writes.const _ id (1:ℝ)).sub (x.fst.add x.snd)).act (v a)).add
      (x.fst.act (v b))).add (x.snd.act (v c))
  intro w
  have eval : f (t.f w) = ∑ i, (e.symm (t.f w)).val i • v i := by
    simpa only [e.apply_symm_apply] using lin (e.symm (t.f w))
  change d w.val = f (t.f w)
  rw [eval,coords]
  simp [d,add_smul,Finset.sum_add_distrib,ite_smul]

end
end WeakSakuma
end
