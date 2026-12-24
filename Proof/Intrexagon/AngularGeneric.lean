module

public import Intrexagon.AngularViewers

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a i z u v w r s : ℝ} {D V : Set ℝ} {A : Pt} {C : Set Pt}
open Graph

def Approach (J : Camera) (K : Knot) (t : ℝ) (A : Pt) :=
  ∃ᶠ i in 𝓝 t, depth J K t i < 0 ∧ proj J K t i = A

def Recurs (J : Camera) (K : Knot) (t : ℝ) (A : Pt) :=
  ∃ᶠ i in 𝓝 t, depth J K t i ≠ 0 ∧ proj J K t i = A

structure Good (J : Camera) (K : Knot) (t : ℝ) (D : Set ℝ) (C : Set Pt) (p : ℝ) : Prop where
  view : Viewing J K t D C
  regular : Regular J K D p
  broad : Broad C (proj J K t p)
  viewers : Reaches J K t C D (proj J K t p)
  others : Reaches J K t C univ (proj J K t p)
  sides : VariesBoth J K t C (proj J K t p)

structure Selected (J : Camera) (K : Knot) (t : ℝ) (D : Set ℝ) (C : Set Pt) (p : ℝ) : Prop
    extends Good J K t D C p where
  same : Approach J K t (proj J K t p)
  dense : C ⊆ closure (C ∩ {z | Approach J K t z})

def Admissible (K : Knot) (t : ℝ) (P : Camera → Set ℝ → Set Pt → ℝ → Prop) :=
  ∀ J D C, Viewing J K t D C →
    ∀ᶠ A : C in residual C, ∀ p ∈ D, proj J K t p = A → P J D C p

theorem Good.mem (g : Good J K t D C p) : p ∈ D := g.regular.choose
theorem Good.time (g : Good J K t D C p) : t ∈ Ioo (p-1) p :=
  ⟨by linarith [(g.view.live g.mem).2],(g.view.live g.mem).1⟩
theorem Good.neg (g : Good J K t D C p) : depth J K t p < 0 := g.view.neg _ g.mem
theorem Good.angle (g : Good J K t D C p) : proj J K t p ∈ C :=
  g.view.cover.onto.subset (mem_image_of_mem _ g.mem)

theorem Good.coverage (g : Good J K t D C p) (a : Recurs J K t (proj J K t p)) :
    Coverage J K t p D C := by
  refine ⟨g.view.compact,g.angle,g.neg,g.viewers p g.mem g.neg.ne rfl,?_,a⟩
  intro i h V v
  exact g.others i (mem_univ _) h.1 h.2 V (by rwa [nhdsWithin_univ])

theorem Selected.cover (s : Selected J K t D C p) : Coverage J K t p D C :=
  s.coverage (s.same.mono fun _ h => ⟨h.1.ne,h.2⟩)

theorem generic_good (K : Knot) (t : ℝ) :
    Admissible K t (fun J D C p => Good J K t D C p) := by
  intro J D C v
  filter_upwards [v.cover.transfer (typical J continuous_subtype_val v.escapes),
    v.rich.broad v.faithful,reaches J K t C v.cover.compact.isClosed,
    reaches J K t C isClosed_univ,v.rich.varies v.compact v.faithful K t]
    with A h w r s u p m e
  refine ⟨v,⟨m,h ⟨p,m⟩ (Subtype.ext e)⟩,?_,?_,?_,?_⟩ <;> rwa [e]

end
end Tame.Angle

end
