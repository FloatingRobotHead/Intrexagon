module

public import Intrexagon.GlideMask

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j x y u v w r L R : ℝ} {I : Set ℝ} {A : Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {M N : Strip ≃ₜ Strip} {f : ℝ → Strip} {S T' : Set ℝ}

theorem PreparedView.of_route {v : Z} (r : Route f (Icc L R) S T' t v)
    (q : ∀ v, Thin f (Icc L R) v) : ∃ M, PreparedView f L t R S M := by
  obtain ⟨A,ρ,c,M,g⟩ := r.move
  exact ⟨M,g.approx,g.height,g.thin ordConnected_Icc q,g.center,fun _ => g.isolated,
    fun _ mi n => g.fix _ ((r.cover.symm ▸ mi : _ ∈ S ∪ T').resolve_left n),
    fun _ m _ d => g.original m d,fun _ m n _ u => g.collision m n u⟩

theorem PreparedView.split (w : PreparedView (Chord.image J K p) L t R S M)
    (h : UpperArc J K p L t R) (sp : SparsePlane J K p)
    (miss : Missing (StraddleB J K p .plane) L t R) (l : Icc L t ⊆ S) :
    ∃ N : Strip ≃ₜ Strip, PL.Made N ∧ OpenHalves (N ∘ Chord.image J K p) L t R ∧
      LowerBy (M ∘ Chord.image J K p) (N ∘ Chord.image J K p) (Icc L t) ∧
      LowerBy (M ∘ Chord.image J K p) (N ∘ Chord.image J K p) (Icc t R) := by
  apply h.split_moved sp miss w.approx
  · exact fun _ mi e => w.iso _ (l mi) (by rw [w.center]; exact e)
  · intro i mi j mj lt
    rw [w.height,w.height] at lt
    exact w.cross _ (l (Ico_subset_Icc_self mi)) mi.2.ne _ (h.track.right (Ioc_subset_Icc_self mj)) lt
  rintro _ ⟨i,mi,rfl⟩ _ ⟨j,mj,rfl⟩ a b
  have eq := w.iso _ (l mi) a
  subst i
  simp only [Function.comp_apply,w.height] at *
  by_cases u : j ∈ S
  · rw [w.iso _ u b]
  have y := h.track.right mj
  rw [w.fixed _ y u,w.center] at b
  have n : j ≠ t := fun e => u (e.symm ▸ l mi)
  exact (h.above _ y n b).le

end
end Tame.Angle

end
