module

public import Intrexagon.ViewChart

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Chord
open Filter Topology Set Placed Support Level Turn Stack
noncomputable section

def Split (J : Camera) (K : Knot) (p : ℝ) :=
  ∀ a b : ℚ, (a:ℝ) < b → (b:ℝ) < (a:ℝ)+1 → front J K p a → front J K p b →
    proj J K p a ≠ proj J K p b

variable {J : Camera} {K : Knot} {p t a b L R : ℝ} {C : Set ℝ}

theorem front.horiz (h : front J K p a) :
    J.X (ray K p a) = (proj J K p a).1 * J.L (ray K p a) := by
  change _ = ((J.L (ray K p a))⁻¹ * J.X (ray K p a)) * J.L (ray K p a)
  rw [mul_comm _ (J.L _),mul_inv_cancel_left₀ (ne_of_gt h)]

theorem marks_differ (h : Faithful J) (ab : a < b) (ba : b < a+1)
    (ha : front J K p a) (hb : front J K p b) (eq : proj J K p a = proj J K p b) :
    (J.L ∘ K.curve) a ≠ (J.L ∘ K.curve) b := by
  intro e
  have dl : J.L (ray K p a) = J.L (ray K p b) := by
    rw [ray,ray,map_sub,map_sub,show J.L (K.curve a) = J.L (K.curve b) from e]
  have dx : J.X (ray K p a) = J.X (ray K p b) := by rw [ha.horiz,hb.horiz,eq,dl]
  have dy : J.Y (ray K p a) = J.Y (ray K p b) := by
    apply mul_left_cancel₀ ha.pos.ne'
    conv_rhs => rw [show alt J K p a = alt J K p b by unfold alt; rw [dl]]
    exact congrArg Prod.snd eq
  have same := h (ray K p a - ray K p b)
    (by rw [map_sub,dl,sub_self]) (by rw [map_sub,dx,sub_self]) (by rw [map_sub,dy,sub_self])
  exact Ray.knot_distinct K ab ba (by simpa [ray] using sub_eq_zero.mp same)

theorem split_generic (h : Family J K t C) : ∀ᶠ p : C in residual C, Split J K p := by
  let T : Set (Set ℝ) := Set.range (fun r : ℚ => {(r:ℝ)})
  have g := clean_generic (J.X.continuous.comp K.continuous)
    (J.L.continuous.comp K.continuous) (show T.Countable from countable_range _) h.misses
  filter_upwards [g] with p clean a b ab ba ha hb same
  let w := through J K p (proj J K p a).1
  have on1 : value (J.X ∘ K.curve) (J.L ∘ K.curve) w a = 0 := by
    rw [through_apply]
    exact sub_eq_zero.mpr ha.horiz
  have on2 : value (J.X ∘ K.curve) (J.L ∘ K.curve) w b = 0 := by
    rw [through_apply,same]
    exact sub_eq_zero.mpr hb.horiz
  have onp : value (J.X ∘ K.curve) (J.L ∘ K.curve) w p = 0 := sub_self _
  have no (i : ℝ) (z : value (J.X ∘ K.curve) (J.L ∘ K.curve) w i = 0) :
      ¬ Varies (J.X ∘ K.curve) (J.L ∘ K.curve) w {i} i := by
    intro vary
    obtain ⟨j,m,lt⟩ := vary.1.exists
    exact lt.ne (mem_singleton_iff.mp m ▸ z)
  exact (Clean.one clean (mem_range_self a) (mem_range_self b) onp
    (marks_differ h.faithful ab ba ha hb same) (mem_singleton _) (mem_singleton _)
    on1 on2).elim (no _ on1) (no _ on2)

theorem Split.thin (s : Split J K p) (short : R < L+1)
    (live : ∀ i ∈ Icc L R, front J K p i) (v : Z) :
    Thin (image J K p) (Icc L R) v := by
  intro i hi j hj ij _ _
  obtain ⟨u,iu,uj⟩ := exists_rat_btwn ij
  obtain ⟨w,uw,wj⟩ := exists_rat_btwn uj
  have ne := s u w uw (by linarith only [hi.1,hj.2,short,iu,wj])
    (live _ ⟨hi.1.trans iu.le,uj.le.trans hj.2⟩)
    (live _ ⟨hi.1.trans (iu.trans uw).le,wj.le.trans hj.2⟩)
  by_contra! all
  exact ne ((all u ⟨iu,uj⟩).trans (all w ⟨iu.trans uw,wj⟩).symm)

end
end Tame.Chord

end
