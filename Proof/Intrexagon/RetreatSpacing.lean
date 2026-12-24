module

public import Intrexagon.ExpansionRun

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

namespace Run
variable {J : Camera} {K : Knot} {p L t R : ℝ} {m : Mode} {n k l : ℕ} {s : Bool}
  (h : Run J K p m L R)

theorem spacing (r : Target J K p L t R) (choice : LevelChoices J K p m)
    (no : ¬ Minor.HasCertificate K) (nk : n < k) (kl : k < l)
    (x : h.inward s n) (y : h.inward s k) : h.d n ≤ h.c l := by
  by_contra! z
  have same := h.last (nk.trans kl).le
  have sg := (same.distinguished z).1
  rw [(h.B n).active.bond.on] at sg
  have eq := h.squeeze nk.le kl.le z.le
  have sgk : Signed m (ordinate J K p (h.b k)) := eq ▸ sg
  have bk := h.recede x.1 nk
  have ak := (h.up l).first.trans_lt (h.recede y.1 kl)
  obtain ⟨u,v,uv,bx,_,dv,cv⟩ := h.internal r
  have br := (h.B n).lt.le.trans (h.dr n)
  have gap := gap_blocks (h.strict x.1 nk) sgk eq.symm
    (fun _ q => r.live _ (Icc_subset_Icc (h.lb k) br q))
  let g := level J K p (ordinate J K p (h.b k))
  have gap' : NonflatGap (orients s g) (h.b k) (h.b n) := by
    obtain ⟨i,m,w⟩ := gap
    exact ⟨i,m,fun e => w ((orients_zero _ _ _).mp e)⟩
  obtain ⟨i,⟨ki,bi⟩,pos⟩ := y.2.1.2 (h.b n)
    ⟨bk,((bx n).trans (uv.le.trans (dv k)))⟩ gap'
  have o : Ordered (h.a l) (h.b n) (h.c l) (h.d n) p :=
    ⟨ak.trans bk,(bx n).trans_lt (uv.trans_le (cv l)),z,(h.dr n).trans_lt r.rp,
      r.pl.trans_le (add_le_add_left (h.la l) _)⟩
  apply no
  apply x.2.prohibit choice o (h.B n) (h.F l) same
  exact ⟨i,⟨ak.trans ki,bi⟩,by rwa [← eq]⟩

theorem subsequence (bad : ¬ ∀ᶠ n in atTop, h.d n ≤ h.c n) :
    ∃ s, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, h.inward s (φ n) := by
  have many : ∃ᶠ n in atTop, h.inward true n ∨ h.inward false n := by
    have f : ∃ᶠ n in atTop, h.c n < h.d n := fun e => bad (e.mono fun _ u => not_lt.mp u)
    apply f.mono
    intro n ne
    obtain ⟨s,x⟩ := (h.retreat ne).side
    cases s with
    | false => exact Or.inr ⟨ne,x⟩
    | true => exact Or.inl ⟨ne,x⟩
  rcases frequently_or_distrib.mp many with a|a
  · exact ⟨true,extraction_of_frequently_atTop a⟩
  exact ⟨false,extraction_of_frequently_atTop a⟩

end Run
end
end Tame.Level

end
