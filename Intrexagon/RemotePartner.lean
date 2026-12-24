module

public import Intrexagon.RemoteListed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

variable {J : Camera} {K : Knot} {p t d h b x e y z a i j : ℝ} {S : Set ℝ}

theorem zero_only (_m : AtPlane J K p i x z) (pin : i ∈ bothSet (signal J K p))
    (all : ∀ u ∈ S, u ∈ bothSet (signal J K p) → ∀ X Y, AtPlane J K p u X Y → X = x) :
    ¬ Movable (sites (reframe J 1 x) K p (keep (signal J K p) i ∩ S)) (change x 1 x,z) := by
  intro mv
  obtain ⟨w,⟨v,⟨⟨zero,pl,mn⟩,vs⟩,on⟩,lt⟩ := mv.1.exists
  have act : AtPlane J K p v (w.2 * J.X (ray K p v)) w.2 :=
    ⟨on.height,on.denom,rfl,zero⟩
  have eq := all v vs ⟨zero,pl pin.2.1,mn pin.2.2⟩ _ _ act
  have h := (reframed act 1 x).horiz
  rw [eq] at h
  exact lt.ne (on.horiz.symm.trans h)

theorem Remote.partner (v : Remote J K p t d h b x e y z)
    (not_pin : b ∉ pins (signal J K p) t) (both : b ∈ bothSet (signal J K p)) :
    ∃ q ∈ Ioo h b, q ∈ bothSet (signal J K p) ∧
      ∃ X U, AtPlane J K p q X U ∧ X ≠ x := by
  by_contra! all
  have m : b ∉ ends (bothSet (signal J K p)) :=
    fun r => not_pin (Or.inr (Or.inl (Or.inr r)))
  obtain ⟨i,ii,si⟩ := (unpinned both m).1 h v.hb
  obtain ⟨j,⟨ij,jb⟩,sj⟩ := (unpinned both m).1 i ii.2
  have jj : j ∈ Ioo h b := ⟨ii.1.trans ij,jb⟩
  have on (k) (mem : k ∈ Ioo h b) (sk : k ∈ bothSet (signal J K p)) :
      ∃ Z, AtPlane J K p k x Z := by
    have ok := site sk.1 (v.front k ⟨v.dh.trans mem.1,mem.2⟩)
    have eq := all k mem sk _ _ ok
    rw [eq] at ok
    exact ⟨_,ok⟩
  obtain ⟨a,mi⟩ := on i ii si
  obtain ⟨c,mj⟩ := on j jj sj
  have ne := v.faithful.distinct mi mj ij (by linarith only [v.dh,ii.1,jb,v.bp,v.pd])
  rcases Clean.movable v.clean (near_mark mi (isOpen_Ioo.mem_nhds ii))
    (near_mark mj (isOpen_Ioo.mem_nhds jj)) ne one_ne_zero x with l|r
  · exact zero_only mi si all l
  exact zero_only mj sj all r

end
end Tame.Level

end
