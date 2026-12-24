module

public import Intrexagon.TiltTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b c i j k z r : ℝ} {f : ℝ → Strip} {I P Q : Set ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ}

theorem Retains.original (u : Retains M k)
    (b : Objection (M ∘ f) i j) (e : ((M ∘ f) i).2.2 = k) :
    Objection f i j ∧ (f i).2.2 = k ∧ (f j).2.2 = k := by
  have hi := (u.iff _).mp e
  have hj := (u.iff _).mp (b.on.trans e)
  refine ⟨?_,hi,hj⟩
  simpa only [Objection,Function.comp_apply,u.fixed _ hi,u.fixed _ hj] using b

theorem Retains.bond (u : Retains M k)
    (hi : front J K p i) (hj : front J K p j)
    (b : Objection (M ∘ Chord.image J K p) i j)
    (e : ((M ∘ Chord.image J K p) i).2.2 = k) :
    Bond J K p j i ∧ ordinate J K p i = k := by
  obtain ⟨r,h,_⟩ := u.original b e
  exact ⟨⟨hj,hi,r.2.symm,r.1⟩,h⟩

theorem TwoRanks.in_first (v : TwoRanks J K p I P Q) (a : i ∈ closure P) :
    front J K p i := v.live _ (closure_minimal v.tk.first v.tk.comp.isClosed a)

theorem TwoRanks.in_last (v : TwoRanks J K p I P Q) (a : j ∈ closure Q) :
    front J K p j := v.live _ (closure_minimal v.tk.last v.tk.comp.isClosed a)

theorem HighSafe.up (b : HighSafe J K p k Q i s) (u : Retains M k)
    (v : TwoRanks J K p I P Q) (mi : i ∈ P) (e : ordinate J K p i = k) :
    UpOK (M ∘ Chord.image J K p) k P Q i s := by
  intro j mj c
  have f := (u.bond (v.live _ (v.tk.first mi)) (v.in_last mj) c ((u.iff _).mpr e)).1
  obtain ⟨a,z⟩ := b j mj f
  exact ⟨u.positive f.high a,u.negative f.low z⟩

theorem LowSafe.down (b : LowSafe J K p k P j s) (u : Retains M k)
    (v : TwoRanks J K p I P Q) (mj : j ∈ Q) (e : ordinate J K p j = k) :
    DownOK (M ∘ Chord.image J K p) k P Q j s := by
  intro i mi c
  have f := (u.bond (v.in_first mi) (v.live _ (v.tk.last mj)) c
    (c.on.symm.trans ((u.iff _).mpr e))).1
  obtain ⟨a,z⟩ := b i mi f
  exact ⟨by simpa using u.negative f.high z,u.positive f.low (by rwa [orients_not,minus_neg])⟩

theorem HighSafe.retained (b : HighSafe J K p k Q i s) (u : Retains M k)
    (v : TwoRanks J K p I P Q) (mi : i ∈ P) (e : ordinate J K p i = k) :
    let f := M ∘ Chord.image J K p
    GermSign f (bothTests f P Q) i s :=
  (b.up u v mi e).germ (v.map M) mi ((u.iff _).mpr e)

theorem LowSafe.retained (b : LowSafe J K p k P j s) (u : Retains M k)
    (v : TwoRanks J K p I P Q) (mj : j ∈ Q) (e : ordinate J K p j = k) :
    let f := M ∘ Chord.image J K p
    GermSign f (bothTests f P Q) j (!s) :=
  (b.down u v mj e).germ (v.map M) mj ((u.iff _).mpr e)

end
end Tame.Level

end
