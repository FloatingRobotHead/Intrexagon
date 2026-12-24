module

public import Intrexagon.Fourfold

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

structure Survey (J : Camera) (K : Knot) (p t : ℝ) (m : Mode) : Prop where
  reg : Regular J K p t m
  list : Listed J K p m
  levels : DepthChoice J K p m
  absent : ¬ Minor.HasCertificate K

def Deficient (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (i j : ℝ) :=
  Bond J K p i j → ¬ CompletePair J K p m i j

variable {a b c d p t i j x h L R : ℝ} {J : Camera} {K : Knot} {m : Mode}
  {D : Set ℝ}

theorem Survey.back (v : Survey J K p t m) : Survey J K.back (-p) (backwards t) m :=
  ⟨v.reg.back,v.list.back,v.levels.back,fun x => v.absent x.back⟩

theorem Deficient.weak (h : Deficient J K p m i j) (f : Bond J K p i j) :
    ¬ OrdinaryFull J K p i j := fun x => h f (Or.inl x)

theorem Deficient.sign (h : Deficient J K p m i j) (f : Bond J K p i j)
    (s : Signed m (ordinate J K p j)) :
    ¬ Full (level J K p (ordinate J K p j)) i j := fun x => h f (Or.inr ⟨s,x⟩)

theorem CompletePair.straddle (h : CompletePair J K p m j i) (f : Bond J K p j i)
    (ne : ¬ Earlier J K p m j i) (live : ∀ u ∈ Icc i j, front J K p u) :
    StraddleB J K p m i j := by
  by_cases s : Signed m (ordinate J K p i)
  · exact f.act rfl s (active_of_full (h.signs f rfl) (gap_blocks ne s f.on live))
  cases m with
  | straight => exact (s (Or.inr rfl)).elim
  | plane =>
    have z : ordinate J K p i ≠ 0 := fun e => s (Or.inl e)
    exact f.ordinary z (h.resolve_right (fun r => s r.1))

theorem CompletePair.forward (h : CompletePair J K p m i j) (f : Bond J K p i j)
    (ne : ¬ Earlier J K p m j i) (live : ∀ u ∈ Icc i j, front J K p u) :
    StraddleF J K p m i j :=
  h.reverse.straddle f.back (fun e => ne e.unback) (back_live live)

theorem BPair.strict (B : BPair J K p m b d) (live : ∀ i ∈ Icc b d, front J K p i) :
    ¬ Earlier J K p m d b := by
  obtain ⟨_,_,lt,l,h⟩ := B.separate live
  exact fun e => lt.not_ge ((h b e).trans (l b (Or.inl le_rfl)))

theorem BPair.enclosed (B : BPair J K p m b d) (live : ∀ i ∈ Icc b d, front J K p i)
    (ab : a ≤ b) (dc : d ≤ c) : ¬ Earlier J K p m c a :=
  fun u => B.strict live (Earlier.trans (Or.inl dc) (u.trans (Or.inl ab)))

theorem Target.walk (r : Target J K p L t R) (li : L ≤ i) (jr : j ≤ R) :
    ∀ u ∈ Icc i j, front J K p u := fun _ q => r.live _ (Icc_subset_Icc li jr q)

theorem Target.guarded (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ a) (ab : a < b) (bc : b < c) (cd : c < d) (dr : d ≤ R)
    (B : StraddleB J K p m b d) : Deficient J K p m a c := by
  intro f full
  exact v.absent ((r.interlace la ab bc cd dr f B.bond).guard v.reg v.list v.levels.1 full B)

theorem Target.guarded_rev (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ a) (ab : a < b) (bc : b < c) (cd : c < d) (dr : d ≤ R)
    (F : StraddleF J K p m a c) : Deficient J K p m d b :=
  fun f full => v.back.absent ((r.interlace la ab bc cd dr F.bond f).reverse.guard v.reg.back
    v.list.back v.levels.2 full.reverse F)

theorem TerminalB.deficient (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (ma : a ∈ D) (mc : c ∈ D)
    (la : L ≤ a) (ab : a < b) (bc : b < c) (cr : c ≤ R) (dr : d ≤ R) :
    Deficient J K p m a c := by
  rcases lt_or_ge c d with cd|dc
  · exact r.guarded v la ab bc cd dr B.active
  intro f full
  exact B.containing ma mc ab.le dc
    (full.forward f (B.toBPair.enclosed (r.walk (la.trans ab.le) dr) ab.le dc) (r.walk la cr))

end
end Tame.Level

end
