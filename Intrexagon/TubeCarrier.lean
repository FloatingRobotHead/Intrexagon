module

public import Intrexagon.TubeExtend
public import Intrexagon.SubdivisionDisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {R : Domain → Sphere} {E : Sphere ≃ₜ World} {F G : Domain → R3} {x : R3} {t : T}
  {a b r : ℝ}
variable {K : Knot} {w : ℝ → R3}

theorem InSpace.carrier (p : InSpace R E F) (r : Reads K R w) (t : Lining F) :
    ∃ G, Nonempty (Carrier K E (OnePoint.some ∘ G)) ∧ Wall G ∧ EqOn G F Tube := by
  obtain ⟨G,c,i,o,g,l⟩ := t.extension
  have j : IsOpen ((OnePoint.some ∘ G) '' OpenDouble) := by
    rw [image_comp]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ o
  have b : (w 1).2 = (w 0).2 := by simpa using congrArg Prod.snd (r.shift 0 1)
  have a (x) (n : ℤ) : (w (x+n)).1 = (w x).1 + n := congrArg Prod.fst (r.shift _ _)
  refine ⟨G,⟨OnePoint.continuous_coe.comp c,
    fun _ h _ k e => i h k (OnePoint.coe_injective e),j,
    fun x => (w x).1,fun x => (w x).2,r.cont.fst,r.cont.snd,a,b,r.bound,?_⟩,l,g⟩
  intro x
  have m : Turn.wrap (w x) ∈ Tube := (r.bound x).le
  change (↑(G (Turn.wrap (w x))) : World) = E (onK K x)
  rw [g m,← p.agrees _ m,r.reads]

theorem InSpace.disk (p : InSpace R E F) (r : Reads K R w) (t : Lining F)
    (n : ¬ Minor.HasCertificate K) : ∃ m, Nonempty (SlopeSquare F m) := by
  obtain ⟨G,⟨c⟩,q,e⟩ := p.carrier r t
  obtain ⟨m,⟨D⟩,_⟩ := c.disk_of_uncertified q n
  have a : slope G m = slope F m := funext fun _ => e (rim_norm _).le
  unfold SlopeSquare at D
  rw [a,e.image_eq] at D
  exact ⟨m,⟨D⟩⟩

end
end Tame.Subdivision

end
