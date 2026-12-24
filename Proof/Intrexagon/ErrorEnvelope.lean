module

public import Intrexagon.SignedTerminal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Filter Topology Turn Stack
noncomputable section

def traceOf (f : ℝ → Strip) (E : Set Times) : Set Strip :=
  (fun u => f u.1) '' closure E ∪ (fun u => f u.2) '' closure E

def envelope (f : ℝ → Strip) (E : Set Times) : Set Strip :=
  {x | buffer (traceOf f E) x ≤ |x.2.2|}

variable {I P Q : Set ℝ} {f : ℝ → Strip} {E : Set Times} {x : Strip} {i j : ℝ}

theorem envelope_closed (f : ℝ → Strip) (E : Set Times) : IsClosed (envelope f E) := by
  have l : LipschitzWith 1 (buffer (traceOf f E)) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa [Real.dist_eq] using buffer_lip (traceOf f E) a b
  exact isClosed_le l.continuous continuous_snd.snd.abs

theorem envelope_mem (t : x ∈ traceOf f E) (nz : x.2.2 ≠ 0) : envelope f E ∈ 𝓝 x := by
  have l : LipschitzWith 1 (buffer (traceOf f E)) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa [Real.dist_eq] using buffer_lip (traceOf f E) a b
  have h : buffer (traceOf f E) x < |x.2.2| := by rw [buffer_eq t]; exact abs_pos.mpr nz
  exact ((l.continuous.tendsto x).eventually_lt (continuous_snd.snd.abs.tendsto x) h).mono fun _ v => v.le

theorem Pieces.bounds (tk : Pieces f I P Q) (sub : E ⊆ P ×ˢ Q) : closure E ⊆ I ×ˢ I :=
  closure_minimal (sub.trans (prod_mono tk.first tk.last)) (tk.comp.prod tk.comp).isClosed

theorem Pieces.trace_closed (tk : Pieces f I P Q) (sub : E ⊆ P ×ˢ Q) :
    IsClosed (traceOf f E) := by
  have inc := tk.bounds sub
  have cp := (tk.comp.prod tk.comp).of_isClosed_subset isClosed_closure inc
  have ct := (tk.cont.prodMap tk.cont).mono inc
  exact (cp.image_of_continuousOn ct.fst).isClosed.union
    (cp.image_of_continuousOn ct.snd).isClosed

theorem Pieces.avoid (tk : Pieces f I P Q) (sub : E ⊆ P ×ˢ Q)
    (mi : i ∈ I) (z : (f i).2.2 = 0)
    (lo : ∀ j, (i,j) ∉ closure E) (hi : ∀ j, (j,i) ∉ closure E) :
    f i ∉ envelope f E := by
  have n : f i ∉ closure (traceOf f E) := by
    rw [(tk.trace_closed sub).closure_eq]
    rintro (⟨⟨a,b⟩,m,e⟩|⟨⟨a,b⟩,m,e⟩)
    · obtain rfl : a = i := tk.inj (tk.bounds sub m).1 mi e
      exact lo b m
    obtain rfl : b = i := tk.inj (tk.bounds sub m).2 mi e
    exact hi a m
  intro w
  change buffer (traceOf f E) (f i) ≤ |(f i).2.2| at w
  rw [z,abs_zero] at w
  exact (buffer_pos n).not_ge w

end
end Tame.Flow

end
