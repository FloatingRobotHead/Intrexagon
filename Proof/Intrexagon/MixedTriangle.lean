module

public import Intrexagon.MixedLower

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L R : ℝ} {D F V : Set ℝ}
  {A : Pt} {C H U : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {f : ℝ → Strip} {S T' : Set ℝ}

theorem Axis.Agrees.trans {A : Pt} {F G H : Axis} (u : F.Agrees G C A) (v : G.Agrees H C A) :
    F.Agrees H C A := by
  obtain ⟨U,a,b⟩ := u
  obtain ⟨V,k,q⟩ := v
  refine ⟨U ∩ V,inter_mem a k,?_⟩
  intro x m y n e
  have p := mul_pos (b x m.1 y n.1 e) (q x m.2 y n.2 e)
  apply pos_of_mul_pos_right _ (sq_nonneg (G.col (x-y)))
  linarith only [p]

theorem Scene.lower_sides (s : Scene J K t D C p)
    (a : Bond J K p i t) (b : Bond J K p j t)
    (d : Bond J K p i j) (w : ¬ OrdinaryFull J K p i j) :
    ∃ F : Axis, F.Shows C (proj J K t p) ∧ F.PlacedOn J K t p i 1 ∧ F.PlacedOn J K t p j (-1) := by
  have si := angle_lower s.world.faithful s.neg a
  have sj := angle_lower s.world.faithful s.neg b
  obtain ⟨x,y,m,S,T',n,h⟩ := persistent s.regular s.neg d w
  obtain ⟨g,q⟩ := h.graph n s.sel.cover (Or.inr si) (Or.inr sj) (s.broad x y n)
  obtain ⟨u,v,_⟩ := h.sides q s.sel.cover si sj d
  refine ⟨⟨x,y,g,1,n,one_ne_zero⟩,q,?_,?_⟩
  · simpa only [Axis.PlacedOn,mul_one] using u
  simpa only [Axis.PlacedOn,mul_one] using v

def LowerWeak (J : Camera) (K : Knot) (p i j : ℝ) :=
  Bond J K p i j ∧ ¬ OrdinaryFull J K p i j

theorem Scene.triangle (s : Scene J K t D C p)
    (a : Bond J K p i t) (b : Bond J K p j t) (c : Bond J K p k t)
    (u : LowerWeak J K p i j) (v : LowerWeak J K p i k) (d : LowerWeak J K p j k)
    (x : ¬ OnCone J K t C i) (y : ¬ OnCone J K t C k) : OnCone J K t C j := by
  obtain ⟨F,f,fi,fj⟩ := s.lower_sides a b u.1 u.2
  obtain ⟨G,g,gi,gk⟩ := s.lower_sides a c v.1 v.2
  obtain ⟨H,h,hj,hk⟩ := s.lower_sides b c d.1 d.2
  have q := f.same_side g (angle_lower s.world.faithful s.neg a) a.low one_ne_zero fi gi x
  have w := g.same_side h (angle_lower s.world.faithful s.neg c) c.low
    (neg_ne_zero.mpr one_ne_zero) gk hk y
  exact f.opposite h (angle_lower s.world.faithful s.neg b) b.low (neg_ne_zero.mpr one_ne_zero)
    fj (by rwa [neg_neg]) (q.trans w) s.angle

theorem MixedArc.weak_after (h : MixedArc J K p L t R) (n : ¬ OftenForward J K p L t)
    (m : i ∈ Ico L t) (a : Bond J K p i t) :
    ∀ᶠ j in 𝓝[<] t, Bond J K p j t → LowerWeak J K p i j := by
  have z : ¬ ∃ᶠ j in 𝓝[<] t, Force J K p i j := fun u => n (h.fixed m u)
  filter_upwards [not_frequently.mp z,((alt_ct a.high).eventually
    (lt_mem_nhds a.lt)).filter_mono nhdsWithin_le_nhds] with j q l b
  have g : Bond J K p i j := ⟨a.low,b.low,a.same.trans b.same.symm,l⟩
  exact ⟨g,fun w => q ⟨g,w⟩⟩

theorem MixedArc.on_cone (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (n : ¬ OftenForward J K p L t) :
    ∀ᶠ i in 𝓝[<] t, Bond J K p i t → OnCone J K t C i := by
  by_contra z
  have w : ∃ᶠ i in 𝓝[<] t, i ∈ Ioo L t ∧ Bond J K p i t ∧ ¬ OnCone J K t C i :=
    ((not_eventually.mp z).and_eventually (eventually_mem_set.mpr (Ioo_mem_nhdsLT h.lt))).mono
      fun _ e => ⟨e.2,not_imp.mp e.1⟩
  obtain ⟨i,mi,a,p⟩ := w.exists
  have u := h.weak_after n (Ioo_subset_Ico_self mi) a
  obtain ⟨j,⟨mj,b,q⟩,d⟩ := (w.and_eventually u).exists
  obtain ⟨k,⟨_,c,r⟩,e,f⟩ := (w.and_eventually (u.and (h.weak_after n (Ioo_subset_Ico_self mj) b))).exists
  exact q (s.triangle a b c (d b) (e c) (f c) p r)

end
end Tame.Angle

end
