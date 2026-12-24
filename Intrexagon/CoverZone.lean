module

public import Intrexagon.CoverRoom

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f : ℝ → Strip} {P Q : Set ℝ} {F : Set Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
  {H : Set Z}

def overErrors (f : ℝ → Strip) (P Q : Set ℝ) (u : Z) :=
  {i ∈ conflicts f P Q | (f i).2 = u}

theorem MiddleData.zone (h : MiddleData J K p L l t r R f)
    (pr : CoveredSide J K p (Ioo l r) (wings L l r R)) (o : OriginalOver J K p f (Icc L R) u)
    (m : i ∈ overErrors f (Ioo l r) (wings L l r R) u) (low : z < (f i).1) :
    ∃ V ∈ 𝓝[Icc L R] i, ∃ H a,
      PushZone f (Ioo l r) (wings L l r R) z u (fun _ => univ) V H a := by
  obtain ⟨⟨mi,j,mj,lt,e⟩,y⟩ := m
  obtain ⟨H,a,c,v,atb,ap,s,ne⟩ := pr.hull (w := (f i).1 + 1) h o.fiber mi y
    (h.traces _ mi _ mj lt e) mi.1.ne' (isOpen_Ioo.mem_nhds mi)
    (Eventually.of_forall fun _ _ m _ _ => m)
  apply s.push h.frame.pieces mi mj (e.symm.trans y) lt low
    (lt_min ap (lt_add_of_pos_right _ one_pos)) c v atb
  exact ne.mono fun _ w => ⟨w.1,w.2.1,subset_univ _⟩

def MiddlePush (f : ℝ → Strip) (L l r R : ℝ) (u : Z) (z : ℝ)
    (F : Set Strip) (M : Strip ≃ₜ Strip) :=
  Pushed f (Icc L R) (Ioo l r) (wings L l r R) z F u
    (ErrorFootprint f (Ioo l r) (wings L l r R)) (fun _ => univ)
    (overErrors f (Ioo l r) (wings L l r R) u) M

theorem MiddleData.push (h : MiddleData J K p L l t r R f)
    (pr : CoveredSide J K p (Ioo l r) (wings L l r R)) (o : OriginalOver J K p f (Icc L R) u)
    (cf : IsClosed F) (free : Tame.Clear.Free f (Icc L R) F u) (pos : 0 < δ) :
    ∃ z M, Stack.Small M δ ∧ MiddlePush f L l r R u z F M := by
  have a := h.frame
  obtain ⟨i,_,b⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr a.whole.le) a.cont.fst
  refine ⟨(f i).1-1,?_⟩
  apply push_targets (B := overErrors f (Ioo l r) (wings L l r R) u) a.cont isCompact_Icc a.inj (a.thin u) cf free h.weak.small
    (fun j e => ⟨a.pieces.first e.1.1,e.2⟩) _ pos
  exact fun j m => h.zone pr o m ((sub_lt_self _ one_pos).trans_le (b (a.pieces.first m.1.1)))

end
end Tame.Level

end
