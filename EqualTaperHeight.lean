module

public import EqualTaperSides

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology
noncomputable section
variable {K : Knot} {l a b r ε : ℝ} {I : Set Space} {h : Space → ℝ}

theorem taper_height (ch : Continuous h) (zero : ∀ y ∈ I, h y = 0)
    (la : l < a) (ab : a < b) (br : b < r) (rl : r < l+1)
    (eq : I = K.curve '' Icc a b)
    (L : 0 < h (K.curve l)) (R : h (K.curve r) < 0) (pos : 0 < ε)
    (hl : ∀ s ∈ Icc l a, |h (K.curve s)| < ε/2/2)
    (hr : ∀ s ∈ Icc b r, |h (K.curve s)| < ε/2/2) :
    ∃ f : Space → ℝ, Continuous f ∧ (∀ y, |f y| < ε) ∧ (∀ y ∈ I, f y = 0) ∧
      (∀ s ∈ Icc l r, K.curve s ∉ I → h (K.curve s) + f (K.curve s) ≠ 0) ∧
      (∀ {t s}, t < s → (∀ u ∈ Icc t s, K.curve u ∈ I) →
        (∀ᶠ v in 𝓝 t, 0 ≤ h (K.curve v) + f (K.curve v)) ∧
        (∀ᶠ v in 𝓝 s, h (K.curve v) + f (K.curve v) ≤ 0)) ∧
      ∀ y ∈ K.curve '' Icc r (l+1), f y = 0 := by
  have on (s : ℝ) (hs : s ∈ Icc a b) : K.curve s ∈ I := by rw [eq]; exact ⟨s,hs,rfl⟩
  have za := zero _ (on a (left_mem_Icc.mpr ab.le))
  have zb := zero _ (on b (right_mem_Icc.mpr ab.le))
  have ar := ab.trans br
  have rb := rl.trans (add_lt_add_left (la.trans ab) 1)
  obtain ⟨p,cp,bp,posp,zp⟩ := raise_arc (x := a) ch la (ar.trans rl)
    (Or.inr ⟨rfl,za,L⟩) (half_pos pos) hl
  obtain ⟨n,cn,bn,posn,zn⟩ := raise_arc (x := b) ch.neg br rb
    (Or.inl ⟨rfl,by simp [zb],neg_pos.mpr R⟩) (half_pos pos)
    (fun t ht => by simpa only [Pi.neg_apply,abs_neg] using hr t ht)
  let f := fun y => p y - n y
  have before (t : ℝ) (lt : l ≤ t) (tb : t ≤ b) : n (K.curve t) = 0 :=
    zn _ ⟨t+1,⟨rl.le.trans (add_le_add_left lt 1),add_le_add_left tb 1⟩,K.periodic _⟩
  have after (t : ℝ) (at' : a ≤ t) (tr : t ≤ r) : p (K.curve t) = 0 :=
    zp _ ⟨t,⟨at',tr.trans rl.le⟩,rfl⟩
  have plane (t) (ht : t ∈ Icc a b) : f (K.curve t) = 0 := by
    simp only [f,before _ (la.le.trans ht.1) ht.2,after _ ht.1 (ht.2.trans br.le),sub_zero]
  have left (t) (lt : l ≤ t) (ta : t < a) : 0 < h (K.curve t) + f (K.curve t) := by
    unfold f
    rw [before t lt (ta.trans ab).le,sub_zero]
    exact posp _ ⟨t,⟨lt,ta.le⟩,rfl⟩ (knot_distinct K ta
      ((ar.trans rl).trans_le (add_le_add_left lt 1)))
  have right (t) (bt : b < t) (tr : t ≤ r) : h (K.curve t) + f (K.curve t) < 0 := by
    have npos := posn _ ⟨t,⟨bt.le,tr⟩,rfl⟩ (knot_distinct K bt (tr.trans_lt rb)).symm
    unfold f
    rw [after t (ab.trans bt).le tr,zero_sub,← sub_eq_add_neg,sub_neg]
    exact sub_pos.mp (by rw [sub_eq_add_neg,add_comm]; exact npos)
  have sides {t s : ℝ} (ts : t < s) := taper_sides (f := fun y => h y + f y) la br eq (by
    rintro t ⟨lt,tb⟩
    rcases lt_or_ge t a with ta|at'
    · exact (left _ lt ta).le
    simp only [zero _ (on t ⟨at',tb⟩),plane t ⟨at',tb⟩,add_zero,le_refl]) (by
    rintro t ⟨at',tr⟩
    rcases lt_or_ge b t with bt|tb
    · exact (right _ bt tr).le
    simp only [zero _ (on t ⟨at',tb⟩),plane t ⟨at',tb⟩,add_zero,le_refl]) ts
  refine ⟨f,cp.sub cn,fun y => (abs_sub _ _).trans_lt
    ((add_lt_add (bp y) (bn y)).trans_eq (add_halves ε)),?_,?_,
    @sides,?_⟩
  · rw [eq]
    rintro _ ⟨t,ht,rfl⟩
    exact plane t ht
  · rintro t ⟨lt,tr⟩ off
    rcases lt_or_ge t a with ta|at'
    · exact (left _ lt ta).ne'
    exact (right _ (lt_of_not_ge fun tb => off (on t ⟨at',tb⟩)) tr).ne
  rintro _ ⟨t,⟨rt,tl⟩,rfl⟩
  unfold f
  rw [zp _ ⟨t,⟨ar.le.trans rt,tl⟩,rfl⟩,zn _ ⟨t,⟨rt,tl.trans (add_le_add_left (la.trans ab).le 1)⟩,rfl⟩,sub_zero]

end
end Tame.Ray.Box.Common

end
