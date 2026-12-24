module

public import Intrexagon.ActiveLimit
public import Intrexagon.Straddlers

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Support Chord
noncomputable section

structure Bond (J : Camera) (K : Knot) (p i j : ℝ) : Prop where
  low : front J K p i
  high : front J K p j
  same : proj J K p i = proj J K p j
  lt : alt J K p i < alt J K p j

def Signed (m : Mode) (k : ℝ) := k = 0 ∨ m = .straight

variable {J : Camera} {K : Knot} {p i j k t : ℝ} {m : Mode}

theorem layer_zero (J : Camera) : layer J 0 = J := by simp [layer]
theorem level_zero (J : Camera) (K : Knot) (p : ℝ) :
    level J K p 0 = signal J K p := by rw [level,layer_zero]

theorem Bond.on (h : Bond J K p i j) : ordinate J K p i = ordinate J K p j :=
  congrArg Prod.snd h.same

theorem Bond.back (h : Bond J K p i j) :
    Bond J K.back (-p) (backwards i) (backwards j) := by
  obtain ⟨l,k,u,v⟩ := h
  constructor <;> simp only [front,proj,alt,back_ray] <;> assumption

theorem StraddleB.bond (a : StraddleB J K p m i j) : Bond J K p j i := by
  rcases a with ⟨x,z,y,h,g,l,_⟩|⟨o,_⟩
  · exact ⟨on_front g,on_front h,(on_proj g).trans (on_proj h).symm,by rwa [on_alt h,on_alt g]⟩
  exact ⟨o.last,o.first,o.same,o.height⟩

theorem StraddleF.bond (a : StraddleF J K p m i j) : Bond J K p i j := by
  simpa only [back_twice,neg_neg,back_back] using (StraddleB.bond a).back

theorem StraddleB.act (a : StraddleB J K p m i j) (e : ordinate J K p i = k)
    (s : Signed m k) : Active (level J K p k) i j := by
  subst k
  rcases a with ⟨x,z,y,h,_,_,act⟩|⟨o,act⟩
  · rwa [ordinate,on_proj h,level_zero]
  rcases s with zero|rfl
  · exact (o.off zero).elim
  exact act

theorem StraddleB.ordinary (a : StraddleB J K p .plane i j) (e : ordinate J K p i ≠ 0) :
    OrdinaryFull J K p j i := by
  rcases a with ⟨x,z,y,h,_,_,_⟩|⟨_,act⟩
  · exact (e (by rw [ordinate,on_proj h])).elim
  exact act

theorem Bond.act (b : Bond J K p j i) (e : ordinate J K p i = k) (s : Signed m k)
    (a : Active (level J K p k) i j) : StraddleB J K p m i j := by
  by_cases z : k = 0
  · rw [z] at a e
    rw [level_zero] at a
    have hi := b.high.mark e
    have hj := b.low.mark (b.on.trans e)
    rw [layer_zero] at hi hj
    rw [b.same] at hj
    exact Or.inl ⟨_,_,_,hi,hj,b.lt,a⟩
  obtain rfl := s.resolve_left z
  subst k
  exact Or.inr ⟨⟨b.high,b.low,b.same,b.lt,z⟩,a⟩

theorem Bond.ordinary (b : Bond J K p j i) (e : ordinate J K p i ≠ 0)
    (a : OrdinaryFull J K p j i) : StraddleB J K p .plane i j :=
  Or.inr ⟨⟨b.high,b.low,b.same,b.lt,e⟩,a⟩

end
end Tame.Level

end
