module
public import SimpleCap
public import FlatThin
public import PLRecognize
public import DiskMarked

@[expose] public section
namespace WeakSakuma.FlatLoop
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section

section
variable {X : Type} [TopologicalSpace X] {γ : T → X} (D : FlatLoop γ)

theorem pl_piece [T2Space X] (N : Numbered D.star) (em : IsClosedEmbedding γ) {L : Finset (Fin N.sk.f)}
    (thin : N.sk.thin L)
    (ex : N.sk.ExactOn L (N.sk.usedEdges L ∪ D.curveEdges N.sk N.v))
    {q : X → R3} {w : D.V → R3} (inj : Injective q ∨ q = 0)
    (lin : ∀ x : ↥D.K.points, q (D.e x) = ∑ i, x.val i • w i) :
    ∃ A, PLFace q (D.mark ⁻¹' N.cells A) (range γ) := by
  have v := D.valence em
  have ne := D.curveEdges_nonempty N.sk N.v N.nerve v
  have degree := D.edge_degree N.sk N.v N.nerve v
  obtain ⟨A,_,rim,con,fr,th,exactOn⟩ :=
    N.sk.simple_cap N.tri N.dis N.nerve.distinct thin
      (D.curveEdges N.sk N.v) ne degree (fun _ => D.simple_cycle N.sk N.v N.nerve em) ex
  refine ⟨A,?_⟩
  rw [D.line_trace N em,← rim]
  apply N.pl_recognize D.mark q inj _ con fr th exactOn
  intro t a b c ab ac bc eq
  obtain ⟨x,hx⟩ := (N.T t).property.2
  exact D.K.chart_form D.e lin ab ac bc x (fun i hi => hx i (by simpa [eq] using hi))

open Terminal.HalfSquare in
theorem prescribe {U : Set X} (em : IsClosedEmbedding γ) (cap : PLFace 0 U (range γ)) :
    ∃ g : StandardDisk → X, IsClosedEmbedding g ∧ range g = U ∧ ∀ s, g (diskBoundary s) = γ s := by
  obtain ⟨f,ef,rf,bf,_⟩ := cap
  let h := (ef.isEmbedding.comp edge_emb).toHomeomorph
  let a := em.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr bf.symm)
  obtain ⟨e,b⟩ := radial_model (a.trans h.symm)
  refine ⟨f ∘ e,ef.comp e.isClosedEmbedding,(e.surjective.range_comp f).trans rf,fun s => ?_⟩
  have bd : e (diskBoundary s) = edge (h.symm (a s)) :=
    (b (s,0)).trans (Subtype.ext (by simp [radiusPoint,edge]))
  rw [comp_apply,bd]
  exact congrArg Subtype.val (h.apply_symm_apply (a s))

end

variable {γ : T → StandardDisk} (D : FlatLoop γ)

theorem disk_piece (N : Numbered D.star) (em : IsClosedEmbedding γ)
    {q : StandardDisk → R3} {w : D.V → R3} (inj : Injective q ∨ q = 0)
    (lin : ∀ x : ↥D.K.points, q (D.e x) = ∑ i, x.val i • w i) :
    ∃ A, PLFace q (D.mark ⁻¹' N.cells A) (range γ) :=
  D.pl_piece N em (D.thin N) (fun x hx => by
    obtain ⟨y,hy⟩ := D.exactness N x (fun t => hx t (Finset.mem_univ _))
    exact ⟨y,fun i _ => hy i⟩) inj lin

include D in
theorem cap (em : IsClosedEmbedding γ) :
    ∃ f : StandardDisk → StandardDisk, IsClosedEmbedding f ∧
      ∀ s, f (diskBoundary s) = γ s := by
  obtain ⟨N⟩ := numbered D.star D.star_nonempty
  obtain ⟨_,h⟩ := D.disk_piece N em (q := 0) (w := 0) (.inr rfl) (by simp)
  obtain ⟨f,ef,_,bd⟩ := prescribe em h
  exact ⟨f,ef,bd⟩

end
end WeakSakuma.FlatLoop
end
