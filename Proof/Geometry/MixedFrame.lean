module
public import OrientedFaces

@[expose] public section
namespace WeakSakuma.Position.Decomposition
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {u : Orientation V} {Z : Set (Coords V)}
    {D : Decomposition K v W Z} {G : Coords V → Coords V}

private theorem mixed_sign (h : D.Field u G) (i : Pieces K Z) {x y : Coords V}
    (ends : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    vol (combine v y.1 - combine v x.1)
      ((1-s) • combine v (G x).1 + s • combine v (G y).1)
      ((1-t) • combine v (G x).2 + t • combine v (G y).2) * D.sign u i x y < 0 := by
  have l := h x i (ends.imp And.left And.left)
  have r := h y i (ends.symm.imp And.right And.right)
  obtain ⟨ok,a,b,_⟩ := D.data.info i
  obtain ⟨hx,hy,ne⟩ := D.pair_of_ends i _ _ ends
  have cancel {S : Finset V} {p q A B : V → ℝ} (c : S.card = 3) (hp : p ∈ K.core S)
      (hq : q ∈ K.core S) (ta : Tangent p A) (tb : Tangent q B) (w : ℝ) :
      dot (normalAt u v S) ((1-w) • combine v A + w • combine v B) = 0 := by
    rw [dot_combo,normal_cancel u v c ta.1 (fun i hi => ta.2 i (hp.2 i hi)),
      normal_cancel u v c tb.1 (fun i hi => tb.2 i (hq.2 i hi)),mul_zero,mul_zero,add_zero]
  have nd : dot (normalAt u v i.val.2) (combine v y.1 - combine v x.1) = 0 := by
    rw [hx.2.2,hy.2.2]
    exact normal_chord u v b hx.2.1 hy.2.1
  rw [sign,pairSign,det_dot (normal_chord u v a hx.1 hy.1) nd
    (cancel a hx.1 hy.1 l.1 r.1 s),
    ← mix_combine,← mix_combine]
  exact mul_neg_of_pos_of_neg (l.2.2.2.mix r.2.2.2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _))
    (neg_lt_zero.mpr (mul_pos (l.2.2.1.mix r.2.2.1 (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _))
      (pair_motion_pos D.data.generic ok a b hx hy ne)))

theorem Field.mixed (h : D.Field u G) (i : Pieces K Z) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, vol (combine v (D.b i).1 - combine v (D.a i).1)
      ((1-s) • combine v (G (D.a i)).1 + s • combine v (G (D.b i)).1)
      ((1-t) • combine v (G (D.a i)).2 + t • combine v (G (D.b i)).2) ≠ 0 :=
  fun _ hs _ ht => left_ne_zero_of_mul (mixed_sign h i (.inl ⟨rfl,rfl⟩) hs ht).ne

theorem Field.branch_sign (h : D.Field u G) (i : Pieces K Z) {x y : Coords V}
    (ends : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i) :
    vol (combine v y.1 - combine v x.1) (combine v (G x).1) (combine v (G x).2) *
      D.sign u i x y < 0 := by
  have z : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  simpa only [sub_zero,one_smul,zero_smul,add_zero] using mixed_sign h i ends z z

theorem Field.turn (h : D.Field u G) (inj : u.Coherent K)
    (i j : Pieces K Z) (ne : i ≠ j) (x y z : Coords V)
    (e : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i)
    (f : x = D.a j ∧ z = D.b j ∨ x = D.b j ∧ z = D.a j) :
    vol (combine v y.1 - combine v x.1) (combine v (G x).1) (combine v (G x).2) *
      vol (combine v z.1 - combine v x.1) (combine v (G x).1) (combine v (G x).2) < 0 := by
  have neg := (D.adjacent inj i j ne x y z e f).2
  have p := mul_pos_of_neg_of_neg (h.branch_sign i e) (h.branch_sign j f)
  rw [mul_mul_mul_comm] at p
  exact lt_of_not_ge fun a => p.not_ge (mul_nonpos_of_nonneg_of_nonpos a neg.le)

end
end WeakSakuma.Position.Decomposition
end
