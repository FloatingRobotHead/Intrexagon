module

public import Intrexagon.OpenErrors

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {a b c d p t x h L l r R : ℝ} {J : Camera} {K : Knot} {m : Mode} {D : Set ℝ}

theorem central_hit (y : signal J K p h = 0) : OnlyWeak J K p m x h := by
  have k : ordinate J K p h = 0 := by
    change alt J K p h * signal J K p h = 0
    rw [y,mul_zero]
  exact fun n => (n ⟨Or.inl k,Or.inl k⟩).elim

theorem UpperCut.left_weak (u : UpperCut J K p L l t)
    (s : Target J K p L t R) (v : Survey J K p t m)
    (mh : h ∈ Ioo l r) (mx : x ∈ Ico L l) (rr : r ≤ R)
    (no : t < h → ¬ StraddleF J K p m x h) : OnlyWeak J K p m x h := by
  rcases lt_trichotomy h t with ht|e|th
  · rcases u.guard with g|g
    · exact (s.guarded v mx.1 mx.2 mh.1 ht s.tr.le (Or.inl g)).only
    exact central_hit (g _ ⟨mx.1.trans_lt (mx.2.trans mh.1),ht⟩)
  · subst h
    exact central_hit v.reg.v.zero
  exact s.only_left mx.1 (mx.2.trans mh.1) (mh.2.le.trans rr) (no th)

theorem upper_twins (s : Target J K p L t R) (v : Survey J K p t m)
    (F : Missing (StraddleF J K p m) L t R) (B : Missing (StraddleB J K p m) L t R)
    (ll : L ≤ l) (lt : l < t) (tr : t < r) (rr : r ≤ R) (u : UpperCut J K p L l t)
    (z : UpperCut J K.back (-p) (backwards R) (backwards r) (backwards t)) :
    WeakMiddle J K p m L l r R := by
  intro h mh
  refine ⟨fun _ mx => u.left_weak s v mh mx rr (fun th =>
    F _ ⟨mx.1,mx.2.trans lt⟩ _ ⟨th,mh.2.le.trans rr⟩),?_⟩
  intro y my
  rcases lt_trichotomy h t with ht|e|th
  · exact s.only_right (ll.trans mh.1.le) (mh.2.trans my.1) my.2
      (B _ ⟨ll.trans mh.1.le,ht⟩ _ ⟨tr.trans my.1,my.2⟩)
  · subst h
    exact central_hit v.reg.v.zero
  rcases z.guard with g|g
  · exact (s.guarded_rev v s.lt.le th mh.2 my.1 my.2
      (show StraddleF J K p m t r from Or.inl g)).only
  have e := g (backwards h) ⟨sub_lt_sub_left (mh.2.trans_le rr) _,sub_lt_sub_left th _⟩
  rw [back_signal] at e
  exact central_hit e

theorem TerminalF.deficient (F : TerminalF J K p m D a c)
    (s : Target J K p L t R) (v : Survey J K p t m)
    (mb : b ∈ D) (md : d ∈ D) (la : L ≤ a) (lb : L ≤ b)
    (bc : b < c) (cd : c < d) (dr : d ≤ R) : Deficient J K p m d b := by
  intro f full
  exact F.back.deficient s.back v.back (mem_image_of_mem _ md) (mem_image_of_mem _ mb)
    (sub_le_sub_left dr _) (sub_lt_sub_left cd _) (sub_lt_sub_left bc _)
    (sub_le_sub_left lb _) (sub_le_sub_left la _) f.back full.reverse

end
end Tame.Level

end
