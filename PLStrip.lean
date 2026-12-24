module
public import SquarePL
public import RimInverse
public import RimPieces
public import SquareAnnulus

@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial
noncomputable section

abbrev Plane := ℝ × ℝ

def slab := {x : Plane | ‖x‖ ≤ 1}

theorem rim_subset_slab : range rim ⊆ slab := by
  rintro _ ⟨s,rfl⟩
  exact (rim_norm s).le

def Formulas (S : Set Plane) (d : Plane → R3) :=
  FiniteAffine S (fun x => (d x).1) ∧ FiniteAffine S (fun x => (d x).2.1) ∧
  FiniteAffine S (fun x => (d x).2.2)

def ChartCoordinate (g : Domain → ℝ) :=
  ∃ (ι : Type) (_ : Finite ι) (c l a b : ι → ℝ),
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ y : Plane, ‖y‖ ≤ 1 →
      ∃ i, g (modOne t,y) = c i + l i * t + a i * y.1 + b i * y.2

def ChartFormulas (F : Domain → R3) :=
  ChartCoordinate (fun z => (F z).1) ∧ ChartCoordinate (fun z => (F z).2.1) ∧
    ChartCoordinate (fun z => (F z).2.2)

end
end WeakSakuma

namespace Tame.Poly
open WeakSakuma Set

theorem formulas_iff {S : Set Plane} {f : Plane → R3} : Formulas S f ↔ Form S f := by
  simp only [Formulas,finite_iff]
  exact ⟨fun h => h.1.prod (h.2.1.prod h.2.2),fun h => ⟨h.fst,h.snd.fst,h.snd.snd⟩⟩

end Tame.Poly

namespace Tame.Subdivision
open Set Function WeakSakuma WeakSakuma.Radial Poly
noncomputable section
variable {F : Domain → R3} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] {D : Set B} {f g : B → ℝ}

abbrev strip := Icc (0:ℝ) 1 ×ˢ range rim
def WrapPL (F : Domain → R3) := Form strip (fun x => F (modOne x.1,x.2))

def angles (F : Domain → R3) (x : T × T) := F (x.1,rim x.2)

theorem WrapPL.angle (w : WrapPL F) (p : Form D f) (q : Form D g) (k : IsCompact D) :
    Form D (fun x => angles F (modOne (f x),modOne (g x))) := by
  have n := (frac_form p k).prod (rim_form q k)
  exact (Form.comp w n (fun x _ => ⟨frac_mem _,mem_range_self _⟩)).congr
    (fun x _ => by simp [angles,modOne])

end
end Tame.Subdivision
end
