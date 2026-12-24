module

public import Intrexagon.PassAdvance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Set Function Filter Topology Metric WeakSakuma Sides Cut Turn
noncomputable section
variable {K : Knot} {G H J : Space ≃ₜ R3} {S D W : Set Space} {a b u v t l r : ℝ}

theorem following (p : ∀ t, BoxAt K t) (h : PL.Made H)
    (la : l < a) (ab : a ≤ b) (br : b < r) (rl : r < l+1)
    (o : IsOpen W) (m : K.curve '' Icc a b ⊆ W)
    (d : IsOpen D) (f : (K.curve '' Icc l r \ D).Finite) :
    ∃ u ∈ Ioo l a, ∃ v ∈ Ioo b r, ∃ (J : Space ≃ₜ R3) (S : Set Space),
      PL.Made J ∧ EqOn J H Dᶜ ∧ S ⊆ W ∧ Links K J S u v := by
  let R : Set ℝ := {v | v ∈ Ioo a r ∧ ∃ u ∈ Ioo l a, ∃ (J : Space ≃ₜ R3) (S : Set Space),
      PL.Made J ∧ EqOn J H Dᶜ ∧ S ⊆ W ∧ Links K J S u v}
  have start : R.Nonempty := by
    obtain ⟨G,x,y,g,q,i,j,k,z,w,n⟩ := (p a).between la (ab.trans_lt br) rl o
      (m ⟨_,left_mem_Icc.mpr ab,rfl⟩) f
    obtain ⟨J,S,t,e,s,l⟩ := q.add g h o w d n
    exact ⟨y,⟨k,z⟩,x,⟨i,j⟩,J,S,t,e,s,l⟩
  suffices ∃ v ∈ R, b < v by
    obtain ⟨v,⟨i,u,j,J,S,t,e,s,w⟩,z⟩ := this
    exact ⟨u,j,v,⟨z,i.2⟩,J,S,t,e,s,w⟩
  by_contra! n
  have bd : BddAbove R := ⟨b,n⟩
  have left : a < sSup R := by
    obtain ⟨v,i⟩ := start
    exact i.1.1.trans_le (le_csSup bd i)
  have right := csSup_le start n
  have sub : (K.curve '' Icc a r \ D).Finite :=
    f.subset (sdiff_subset_sdiff_left (image_mono (Icc_subset_Icc la.le le_rfl)))
  obtain ⟨G,x,y,g,q,i,j,k,z,w,e⟩ := (p _).between left (right.trans_lt br) (rl.trans (add_lt_add_left la 1)) o
    (m ⟨_,⟨left.le,right⟩,rfl⟩) sub
  obtain ⟨v,t,vx⟩ := exists_lt_of_lt_csSup start j
  have vy := (le_csSup bd t).trans_lt k
  obtain ⟨b0,u,ul,J,S,hj,c,s,L⟩ := t
  obtain ⟨M,B,y0,y1,y2,y3⟩ := Links.advance L q (ul.2.trans i) vx vy
    (z.trans (rl.trans (add_lt_add_left ul.1 1))) g hj o s w d e
  exact k.not_ge (le_csSup bd (show y ∈ R from
    ⟨⟨left.trans k,z⟩,u,ul,M,B,y0,y1.trans c,y2,y3⟩))

end
end Tame.View

end
