module

public import Intrexagon.JointSweep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear Classical

variable {p t a b c i j k x y z : ℝ} {m : Mode} {f : ℝ → Strip} {I P Q : Set ℝ} {F : Set Strip}
  {δ : ℝ} {u : Z}
variable {s : Bool} {duty : ℝ → ℝ → Option Bool} {E : Set Flow.Times} {A : Set Strip}

def denied (f : ℝ → Strip) (m : Mode) (E : Set Flow.Times)
    (duty : ℝ → ℝ → Option Bool) (s : Bool) : Set Flow.Times :=
  {w | w ∈ E ∧ (f w.1).2 = (f w.2).2 ∧
    ¬ (Signed m (f w.1).2.2 ∧ duty (f w.1).2.2 w.1 = some s)}

def forbidden (f : ℝ → Strip) (m : Mode) (P Q : Set ℝ)
    (duty : ℝ → ℝ → Option Bool) (s : Bool) : Set Strip :=
  f '' (closure P ∩ closure Q) ∪
    (fun u => f u.1) '' closure (denied f m (bothTests f P Q) duty s)

def broaden (m : Mode) (A : Set Strip) : Set Strip :=
  {x | buffer A x ≤ if m = .plane then |x.2.2| else 0}

def signStops (f : ℝ → Strip) (m : Mode) (P Q : Set ℝ)
    (duty : ℝ → ℝ → Option Bool) (F : Set Strip) (δ : ℝ) (s : Bool) : Set Strip :=
  (F ∪ stillSet δ m) ∪ broaden m (forbidden f m P Q duty s)

theorem broaden_closed (m : Mode) (A : Set Strip) : IsClosed (broaden m A) := by
  apply isClosed_le (buffer_cont _)
  by_cases e : m = .plane
  · simp only [ite_eq_left e]
    exact continuous_snd.snd.abs
  simp only [ite_eq_right e]
  exact continuous_const

theorem broaden_sub (m : Mode) (A : Set Strip) : A ⊆ broaden m A := by
  intro x t
  change buffer A x ≤ _
  rw [buffer_eq t]
  split
  · exact abs_nonneg _
  exact le_rfl

theorem broaden_germ {x} (t : x ∈ A) (nz : ¬ Signed m x.2.2) :
    broaden m A ∈ 𝓝 x := by
  have h : buffer A x < |x.2.2| := by
    rw [buffer_eq t]
    exact abs_pos.mpr fun a => nz (.inl a)
  have p : m = .plane := by cases m <;> first | rfl | exact (nz (.inr rfl)).elim
  filter_upwards [((buffer_cont _).tendsto x).eventually_lt
    (continuous_snd.snd.abs.tendsto x) h] with y hy
  change buffer A y ≤ _
  rw [ite_eq_left p]
  exact hy.le

theorem broaden_off {x} (cl : IsClosed A) (t : x ∉ A) (sg : Signed m x.2.2) :
    x ∉ broaden m A := by
  have p := buffer_pos (show x ∉ closure A by rwa [cl.closure_eq])
  intro u
  change buffer A x ≤ _ at u
  split at u
  · rename_i e
    subst m
    rw [signed_plane sg,abs_zero] at u
    exact p.not_ge u
  exact p.not_ge u

theorem forbidden_closed (tk : Pieces f I P Q) (m : Mode) (duty : ℝ → ℝ → Option Bool) (s : Bool) :
    IsClosed (forbidden f m P Q duty s) := by
  have b : closure P ∩ closure Q ⊆ I :=
    inter_subset_left.trans (closure_minimal tk.first tk.comp.isClosed)
  have c := tk.comp.of_isClosed_subset (isClosed_closure.inter isClosed_closure) b
  have q : closure (denied f m (bothTests f P Q) duty s) ⊆ I ×ˢ I :=
    by
      have w : denied f m (bothTests f P Q) duty s ⊆ bothTests f P Q := fun _ u => u.1
      exact (closure_mono w).trans (pairedReview tk).bounds
  have a := (tk.comp.prod tk.comp).of_isClosed_subset isClosed_closure q
  exact (c.image_of_continuousOn (tk.cont.mono b)).isClosed.union
    (a.image_of_continuousOn (((tk.cont.prodMap tk.cont).mono q).fst)).isClosed

theorem stop_joint (mi : i ∈ closure P) (mj : i ∈ closure Q) :
    f i ∈ signStops f m P Q duty F δ s :=
  Or.inr (broaden_sub _ _ (Or.inl ⟨i,⟨mi,mj⟩,rfl⟩))

theorem stop_assigned (h : (i,j) ∈ bothTests f P Q) (eq : (f i).2 = (f j).2)
    (z : duty (f i).2.2 i ≠ some s) : f i ∈ signStops f m P Q duty F δ s :=
  Or.inr (broaden_sub _ _ (Or.inr ⟨(i,j),subset_closure ⟨h,eq,fun a => z a.2⟩,rfl⟩))

theorem stop_unsigned (h : (i,j) ∈ bothTests f P Q) (eq : (f i).2 = (f j).2)
    (z : ¬ Signed m (f i).2.2) : signStops f m P Q duty F δ s ∈ 𝓝 (f i) :=
  mem_of_superset (broaden_germ (A := forbidden f m P Q duty s)
    (Or.inr ⟨(i,j),subset_closure ⟨h,eq,fun a => z a.1⟩,rfl⟩) z) subset_union_right

end
end Tame.Level

end
