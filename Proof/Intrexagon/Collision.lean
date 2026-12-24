module

public import Intrexagon.ComponentGroups

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn Function
noncomputable section

abbrev Pair := Strip × Strip
abbrev Dir := {n : Z // ‖n‖ = 1}

def bad (A B : Set Strip) : Set Pair :=
  {x | x ∈ A ×ˢ B ∧ x.1.2 = x.2.2 ∧ x.2.1 < x.1.1}

def along (A B : Set Strip) (n : Z) : Set Pair :=
  {x | x ∈ A ×ˢ B ∧ ∃ a : ℝ, 0 < a ∧ x.2.2 = x.1.2 + a • n}

def NoRay (A B : Set Strip) :=
  ∀ x ∈ bad A B, ∃ n : Dir,
    connectedComponentIn (closure (bad A B)) x ⊆ (closure (along A B n.val))ᶜ

def MeetAt (A B : Set Strip) (u : Z) := ∀ x ∈ A, x ∈ B → x.2 = u

variable {A B : Set Strip} {u : Z}

theorem bad_compact (ca : IsCompact A) (cb : IsCompact B) :
    IsCompact (closure (bad A B)) :=
  (ca.prod cb).of_isClosed_subset isClosed_closure (closure_minimal
    (fun _ h => h.1) (ca.prod cb).isClosed)

theorem NoRay.parts (h : NoRay A B) (ca : IsCompact A) (cb : IsCompact B) :
    ∃ (ι : Type) (D : ι → Set Pair) (n : ι → Dir),
      (∀ i, IsClosed (D i) ∧ IsClosed (closure (bad A B) \ D i) ∧
        D i ⊆ (closure (along A B (n i).val))ᶜ) ∧ Pairwise (Disjoint on D) ∧
      bad A B ⊆ ⋃ i, D i := by
  obtain ⟨ι,_,W,n,w,g⟩ := Clear.groups (bad_compact ca cb) (B := bad A B) subset_closure
    (fun n : Dir => (closure (along A B n.val))ᶜ) (fun _ => isClosed_closure.isOpen_compl)
    (fun x hx => by
      obtain ⟨n,e⟩ := h _ hx
      rw [connectedComponentIn_eq_image x.property] at e
      exact ⟨n,image_subset_iff.mp e⟩)
  exact ⟨ι,W,n,fun i => ⟨(w.comp i).isClosed,(w.comp' i).isClosed,g i⟩,w.dis,w.cover⟩

namespace Speed
variable (d : Speed A B u)

def liftAt (e : Event) : Strip := (e.1.1+e.2*d.v e.1.2,e.1.2)
def recover (e : Event) : Pair := (d.liftAt e,e.1)

theorem lift_cont : Continuous d.liftAt :=
  (continuous_fst.fst.add (continuous_snd.mul (d.cont.comp continuous_fst.snd))).prodMk
    continuous_fst.snd

theorem recover_cont : Continuous d.recover := d.lift_cont.prodMk continuous_fst

theorem lift_fall (a : Strip) (s : ℝ) : d.liftAt (d.fall a s,s) = a := by
  simp [liftAt,fall]

def crashes : Set Event :=
  {e | e.2 ∈ Icc (0:ℝ) 1 ∧ e.1.2 ≠ u ∧ d.recover e ∈ A ×ˢ B}

theorem crashes_bad (meet : MeetAt A B u) {e : Event} (m : e ∈ d.crashes) :
    e.2 ∈ Ioo (0:ℝ) 1 ∧ d.recover e ∈ bad A B := by
  obtain ⟨⟨lo,hi⟩,ne,a,b⟩ := m
  have lt : e.1.1 < (d.liftAt e).1 := by
    have le : e.1.1 ≤ (d.liftAt e).1 := le_add_of_nonneg_right (mul_nonneg lo (d.nn _))
    exact le.lt_of_ne (fun eq => ne (meet _ (show e.1 ∈ A from
      (show d.liftAt e = e.1 from Prod.ext eq.symm rfl) ▸ a) b))
  have good := d.good (d.liftAt e) a e.1 b rfl ne
  change e.1.1 < e.1.1+e.2*d.v e.1.2 at lt
  change e.1.1+e.2*d.v e.1.2 - e.1.1 < d.v e.1.2 at good
  exact ⟨⟨lo.lt_of_ne (by intro h; rw [← h] at lt; linarith),
    hi.lt_of_ne (by intro h; rw [h] at good; linarith)⟩,⟨a,b⟩,rfl,lt⟩

end Speed
end
end Tame.Flow

end
