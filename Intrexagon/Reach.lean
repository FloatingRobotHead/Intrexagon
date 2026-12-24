module

public import Intrexagon.RowTrack

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Placed
open Filter Topology Matrix Minor Sight Level
noncomputable section

def Reach (K : Knot) (p : ℝ) (F : ℕ → Hom) (t : ℝ) (R : Row) : Prop :=
  Nonempty (Track K p F t R)

variable {K : Knot} {p a b x c d : ℝ} {F : ℕ → Hom} {A B X C D : Row}

theorem Reach.reindex (h : Reach K p F a A) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Reach K p (F ∘ k) a A := by
  obtain ⟨T⟩ := h
  exact ⟨T.u ∘ k,T.w ∘ k,T.time.comp hk,fun i => T.pos (k i),T.limit.comp hk⟩

def Pair (K : Knot) (p : ℝ) (F : ℕ → Hom) (a b : ℝ) (A B : Row) : Prop :=
  ∃ U : Track K p F a A, ∃ V : Track K p F b B, U.Earlier V

theorem Pair.inscribed
    (bx : b < x) (xc : x < c) (cd : c < d) (dp : d < p) (pa : p < a+1)
    (pair : Pair K p F a b A B) (hx : Reach K p F x X)
    (hc : Reach K p F c C) (hd : Reach K p F d D) (view : ∀ i, F i (1,0) = eye)
    (test : Test ![A,B,X,C,D,eye]) : Minor.HasCertificate K := by
  obtain ⟨U,V,uv⟩ := pair
  obtain ⟨W⟩ := hx
  obtain ⟨Y⟩ := hc
  obtain ⟨Z⟩ := hd
  let P := Track.origin K p view
  exact U.finish V W Y Z P uv (V.earlier W bx) (W.earlier Y xc)
    (Y.earlier Z cd) (Z.earlier P dp) pa test

theorem Reach.inscribed
    (ab : a < b) (bx : b < x) (xc : x < c) (cd : c < d) (dp : d < p) (pa : p < a+1)
    (ha : Reach K p F a A) (hb : Reach K p F b B) (hx : Reach K p F x X)
    (hc : Reach K p F c C) (hd : Reach K p F d D) (view : ∀ i, F i (1,0) = eye)
    (test : Test ![A,B,X,C,D,eye]) : Minor.HasCertificate K := by
  obtain ⟨U⟩ := ha
  obtain ⟨V⟩ := hb
  exact Pair.inscribed bx xc cd dp pa ⟨U,V,U.earlier V ab⟩ hx hc hd view test

end
end Tame.Placed

end
