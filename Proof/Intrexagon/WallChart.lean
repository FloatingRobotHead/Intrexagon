module

public import MarkedTower
public import RimSlope

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace WeakSakuma
open Set Function Topology Tower Position Radial
noncomputable section
variable {F G : Domain → R3} {m : ℤ}

def Wall (F : Domain → R3) : Prop :=
  ∃ G : Domain → R3, ChartFormulas G ∧ ∀ s y, ‖y‖ = 1 → F (s,y) = G (s,y)

open Tame.Poly Tame.Subdivision in
theorem Wall.wrap (w : Wall F) : Tame.Subdivision.WrapPL F := by
  obtain ⟨G,pl,eq⟩ := w
  have pull {g : Domain → ℝ} (h : ChartCoordinate g) :
      Form strip (fun z => g (modOne z.1,z.2)) := by
    obtain ⟨ι,fin,c,l,a,b,q⟩ := h
    have t := Writes.ident strip id
    exact Writes.select (fun i z => c i + l i * z.1 + a i * z.2.1 + b i * z.2.2)
      (fun i => (((Writes.const _ id _).add (t.fst.mul _)).add (t.snd.fst.mul _)).add (t.snd.snd.mul _))
      (fun z hz => q _ hz.1.1 hz.1.2 _ (rim_subset_slab hz.2))
  refine ((pull pl.1).prod ((pull pl.2.1).prod (pull pl.2.2))).congr ?_
  rintro ⟨t,y⟩ ⟨_,s,m⟩
  exact (eq _ _ (m ▸ rim_norm s)).symm

theorem Wall.planes (w : Wall F) :
    ∃ S : Set PlaneTest, S.Finite ∧ ∀ x ∈ F '' Tube, x ∉ F '' OpenTube →
      ∃ p ∈ S, p.eval x = 0 := by
  obtain ⟨S,fin,h⟩ := rim_planes w.wrap
  refine ⟨S,fin,?_⟩
  rintro _ ⟨⟨s,y⟩,hy,rfl⟩ no
  have one : ‖y‖ = 1 := le_antisymm hy (le_of_not_gt fun lt => no ⟨(s,y),lt,rfl⟩)
  exact h s y one

theorem Wall.boundary (w : Wall F) (m : ℤ) :
    ∃ g : Plane → R3, Tame.Poly.Form (range rim) g ∧ ∀ s, g (rim s) = slope F m s := by
  exact rim_slope w.wrap m

theorem Wall.polygon (w : Wall F) (cf : Continuous F) (m : ℤ) :
    Polygonal (range (slope F m)) := by
  obtain ⟨g,l,b⟩ := w.boundary m
  have e : g ∘ rim = slope F m := funext b
  rw [← e]
  apply rim_polygon l
  rw [e]
  exact cf.comp (continuous_id.prodMk (rim_cont.comp (continuous_const_smul m)))

end
end WeakSakuma

end
