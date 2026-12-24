module

public import Intrexagon.TubeAffine
public import Intrexagon.WallChart

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {R : Domain → Sphere} {E : Sphere ≃ₜ World} {F : Domain → R3} {x y : R3} {u z : Plane}
  {t : T} {a b r : ℝ}

theorem InSpace.wrap (p : InSpace R E F) : WrapPL F := by
  let A := Icc (0:ℝ) (1/2) ×ˢ Poly.edge
  let B := Icc (1/2:ℝ) 1 ×ˢ Poly.edge
  let l (x : R3) : R3 := (1 - 4*x.1,x.2)
  let r (x : R3) : R3 := (4*x.1-3,x.2)
  have m : MapsTo l A flank := by
    rintro x ⟨⟨a,b⟩,h⟩
    exact ⟨box_iff.mpr ⟨east_bounds a b,rim_subset_slab h⟩,edge_iff.mp h⟩
  have n : MapsTo r B flank := by
    rintro x ⟨⟨a,b⟩,h⟩
    exact ⟨box_iff.mpr ⟨west_bounds a b,rim_subset_slab h⟩,edge_iff.mp h⟩
  have w := Writes.ident (univ : Set R3) id
  have g : Form univ l := ((Writes.const _ id _).sub (w.fst.mul 4)).prod w.snd
  have h : Form univ r := ((w.fst.mul 4).sub (Writes.const _ id _)).prod w.snd
  have e : Form A (F ∘ Turn.wrap) := (p.eastForm.comp (g.mono (subset_univ _)) m).congr (by
    intro x _; exact congrArg F (east_back x.1 x.2))
  have f : Form B (F ∘ Turn.wrap) := (p.westForm.comp (h.mono (subset_univ _)) n).congr (by
    intro x _; exact congrArg F (west_back x.1 x.2))
  apply (e.join f).mono
  rintro x ⟨⟨a,b⟩,h⟩
  exact (le_total x.1 (1/2)).imp (fun t => ⟨⟨a,t⟩,h⟩) (fun t => ⟨⟨t,b⟩,h⟩)

theorem chart_coord {g : Domain → ℝ} (p : Form (Icc (0:ℝ) 1 ×ˢ slab) (g ∘ Turn.wrap)) :
    ChartCoordinate g := by
  obtain ⟨A,a,t⟩ := p
  have := a.fintype
  refine ⟨A,inferInstance,fun r => r.val 0,fun r => r.val.linear (1,0),
    fun r => r.val.linear (0,1,0),fun r => r.val.linear (0,0,1),?_⟩
  intro x l r y m
  obtain ⟨b,j,e⟩ := t (x,y) ⟨⟨l,r⟩,m⟩
  refine ⟨⟨b,j⟩,?_⟩
  change (g ∘ Turn.wrap) (x,y) = b 0 + b.linear (1,0)*x + b.linear (0,1,0)*y.1 + b.linear (0,0,1)*y.2
  rw [e,id_eq,show b (x,y) = b.linear (x,y) + b 0 from congrFun b.decomp _]
  have k : (x,y) = x • ((1,0):R3) + y.1 • ((0,1,0):R3) + y.2 • ((0,0,1):R3) := by ext <;> simp
  rw [k,map_add,map_add,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

theorem WrapPL.wall (p : WrapPL F) : Wall F := by
  classical
  let g (u : Domain) := if u ∈ skin then F u else (0:R3)
  have h : Form (Icc (0:ℝ) 1 ×ˢ slab) (g ∘ Turn.wrap) := by
    have m : Form strip (g ∘ Turn.wrap) := (show Form strip (F ∘ Turn.wrap) from p).congr
      (fun _ i => (ite_eq_left (show Turn.wrap _ ∈ skin from edge_iff.mp i.2)).symm)
    let B := (Icc (0:ℝ) 1 ×ˢ slab) \ strip
    have n : Form B (g ∘ Turn.wrap) := (Writes.const _ id 0).congr (by
      intro x i
      exact (ite_eq_right (show Turn.wrap x ∉ skin from fun t => i.2 ⟨i.1.1,edge_iff.mpr t⟩)).symm)
    exact (m.join n).mono (fun x i => or_iff_not_imp_left.mpr fun j => ⟨i,j⟩)
  exact ⟨g,⟨chart_coord h.fst,chart_coord h.snd.fst,chart_coord h.snd.snd⟩,
    fun t z i => (ite_eq_left (show (t,z) ∈ skin from i)).symm⟩

end
end Tame.Subdivision

end
