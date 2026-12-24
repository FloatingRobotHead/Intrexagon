module
public import ClipBlend
public import FlatTools

@[expose] public section
namespace WeakSakuma.Position
open Set
noncomputable section

open Tame.Poly

theorem joinMap_flat (δ : ℝ) (C D A B P Q : R3) (a b c d : ℝ) :
    FlatCover (range (fun p : ℝ × ℝ =>
      joinMap δ C D A B P Q p.1 (a + b * p.2) (c + d * p.2))) 2 := by
  rw [← image_univ]
  apply FlatCover.of_form
  let w := Writes.ident (Set.univ : Set (ℝ × ℝ)) (id : ℝ × ℝ → ℝ × ℝ)
  have part (G H : R3) (r s : ℝ) :
      Form univ (fun p : ℝ × ℝ => blend p.1 (r + s * p.2) G H) := by
    have u := (Writes.const _ _ r).add (w.snd.mul s)
    have m := w.fst.neg.mx (u.mn w.fst)
    exact ((u.sub m).act G).add (m.act H)
  exact (((((Writes.const _ _ 1).sub w.fst).act C).add (w.fst.act D)).add
    ((part A B a b).smul δ)).add ((part P Q c d).smul δ)

end
end WeakSakuma.Position
end
