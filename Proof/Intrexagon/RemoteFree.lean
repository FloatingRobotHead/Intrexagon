module

public import Intrexagon.MovingGap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

variable {J : Camera} {K : Knot} {p t d h b x e y z s q A U c : ℝ}

theorem NoTies.pan (r : NoTies J K p t) (m : AtPlane J K p d x e) (nz : s ≠ 0) :
    Moves (reframe J s x) K p d 0 e 1 ∨ Plus ((reframe J s x).X ∘ ray K p) p := by
  have md (u) : keep (signal J K p) u ∈ catalog (signal J K p) t :=
    Or.inl (mem_range_self _)
  have pp : signal J K p p = 0 := by simp [signal,ray]
  have sep : (J.L ∘ K.curve) d ≠ (J.L ∘ K.curve) p := by
    intro eq
    have h := positive m
    simp only [ray,map_sub,show J.L (K.curve d) = J.L (K.curve p) from eq,
      sub_self,lt_self_iff_false] at h
  have po : value (J.X ∘ K.curve) (J.L ∘ K.curve) (through J K p x) p = 0 := by
    simp [through_apply,signed,ray]
  have eq := (through_apply J K p x d).trans (on_line m)
  rcases Clean.one r (md d) (md p) po sep ⟨m.level,id,id⟩ ⟨pp,id,id⟩ eq po with lo|hi
  · left
    have f : Free (reframe J s x) K p d (change x s x) e := by
      intro S l
      have vv : Varies (J.X ∘ K.curve) (J.L ∘ K.curve) (through J K p x)
          (keep (signal J K p) d ∩ S) d := by
        refine ⟨(lo.1.and_eventually l).mono ?_,(lo.2.and_eventually l).mono ?_⟩
        all_goals exact fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩
      have mv := Varies.moves (S := keep (signal J K p) d ∩ S) m (fun _ h => h.1.1) vv nz x
      have sub : sites (reframe J s x) K p (keep (signal J K p) d ∩ S) ⊆
          sites (reframe J s x) K p S := by
        rintro _ ⟨u,j,k⟩
        exact ⟨u,j.2,k⟩
      exact ⟨mv.1.mono (fun _ h => ⟨sub h.1,h.2⟩),mv.2.mono (fun _ h => ⟨sub h.1,h.2⟩)⟩
    simpa only [change,sub_self,mul_zero] using f.both.2
  right
  simp only [Varies,through_apply] at hi
  have same (u : ℝ) : ((reframe J s x).X ∘ ray K p) u = s*signed J K p x u := by
    simp [reframe,signed]
  rcases nz.lt_or_gt with n|a
  · exact hi.1.mono fun u g => (same u).symm ▸ mul_pos_of_neg_of_neg n g.2
  exact hi.2.mono fun u g => (same u).symm ▸ mul_pos a g.2

theorem Remote.unlisted_pos (v : Remote J K p t d h b x e y z)
    (hq : h < q) (qb : q < b) (mq : AtPlane J K p q A U) (ne : A ≠ x)
    (plus : Plus (signal J K p) b) (sw : Switch (signal J K p) q 1)
    (flat : ∀ᶠ u in 𝓝 p, signal J K p u = 0) : Minor.HasCertificate K := by
  have nz := inv_ne_zero (sub_ne_zero.mpr ne)
  let R := reframe J (A-x)⁻¹ x
  have zero : change x (A-x)⁻¹ x = 0 := by simp [change]
  have mb := reframed v.mid (A-x)⁻¹ x
  have mh := reframed v.upper (A-x)⁻¹ x
  have md := reframed v.lower (A-x)⁻¹ x
  have mq' : AtPlane R K p q 1 U := by
    simpa only [change,inv_mul_cancel₀ (sub_ne_zero.mpr ne)] using reframed mq (A-x)⁻¹ x
  rw [zero] at mb mh md
  by_cases low : Moves R K p d 0 e 1
  · apply Minor.HasCertificate.back
    exact gap_positive (back_order qb) (back_order hq) (back_order v.dh)
      (back_lt_neg.mpr v.pd) (neg_lt_back_add.mpr v.bp) (back_on mb) (back_plus plus) (back_on mq')
      (back_on mq') (Or.inr ⟨rfl,back_switch sw⟩) (back_on mh) low.back zero_lt_one v.high v.low
  have viewer := (v.clean.pan v.lower nz).resolve_left low
  have high := v.clean.one v.lower v.upper (v.low.trans v.high).ne nz
  rw [zero] at high
  have move := (high.resolve_left (fun m => low m.both.2)).both.2
  exact Pan.moving_gap v.dh hq qb v.bp v.pd mb mq' move md plus sw zero_lt_one v.low v.high viewer flat

theorem Remote.pin (v : Remote J K p t d h b x e y z)
    (both : b ∈ bothSet (signal J K p)) (flat : ∀ᶠ u in 𝓝 p, signal J K p u = 0)
    (absent : ¬ Minor.HasCertificate K) : b ∈ pins (signal J K p) t := by
  by_contra un
  obtain ⟨q,⟨hq,qb⟩,sq,A,U,mq,ne⟩ := v.partner un both
  apply absent
  rcases both_switch sq with pos | neg
  · exact v.unlisted_pos hq qb mq ne both.2.1 pos flat
  exact v.flip.unlisted_pos hq qb (flip_mark mq) ne (by simpa [opposite_signal] using both.2.2)
    (by rw [opposite_signal]; exact switch_flip neg) (by simpa [opposite_signal] using flat)

theorem Remote.conclusion (v : Remote J K p t d h b x e y z)
    (both : b ∈ bothSet (signal J K p)) (flat : ∀ᶠ u in 𝓝 p, signal J K p u = 0)
    (bc : b < c) (cp : c ≤ p) (front : ∀ u ∈ Ioo b c, 0 < J.L (ray K p u))
    (absent : ¬ Minor.HasCertificate K) :
    Restricted (signal J K p) d h b c ∨ Restricted (-(signal J K p)) d h b c :=
  v.listed (v.pin both flat absent) both bc cp front absent

end
end Tame.Level

end
