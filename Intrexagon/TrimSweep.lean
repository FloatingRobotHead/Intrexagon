module

public import Intrexagon.OuterVisits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z l r : ℝ} {g : ℝ → Strip}
  {I P D B V : Set ℝ} {F : Set Strip} {ε : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z}

variable {X U : Set Z} {S : ℝ → ℝ → Prop}

theorem quiet_window (k : IsCompact X) (q : IsTotallyDisconnected X)
    (o : IsOpen U) (m : u ∈ U) :
    ∃ V, IsOpen V ∧ u ∈ V ∧ V ⊆ U ∧ X ∩ closure V ⊆ V := by
  have thin : Graph.Thin X := ⟨fun _ => X,fun _ => ⟨k,q⟩,subset_iUnion (fun _ : ℕ => X) 0⟩
  obtain ⟨V,W,v,w,d,p,r,z⟩ := thin.separate (isClosed_singleton (x := u)) o.isClosed_compl
    (disjoint_singleton_left.mpr fun h => h m)
  have b : closure V ⊆ Wᶜ := closure_minimal (disjoint_left.mp d) w.isClosed_compl
  exact ⟨V,v,p rfl,fun _ h => by_contra fun n => b (subset_closure h) (r n),
    fun _ h => (z h.1).resolve_right (b h.2)⟩

theorem radial_offers {P : Set Z → Prop} (p : Offers X (U \ {u}) P) :
    Offers X (U \ {u}) (fun D => P D ∧ ∀ x ∈ D, ∀ y ∈ D, dist x u / 2 < dist y u) := by
  intro x v
  obtain ⟨V,w,k⟩ := p x v
  have d : 0 < dist x u := dist_pos.mpr v.2.2
  obtain ⟨r,l,h⟩ := exists_between (half_lt_self d)
  have c := (continuous_id.dist (continuous_const (y := u))).tendsto x
  refine ⟨_,inter_mem w (inter_mem ((c.div_const 2).eventually (gt_mem_nhds l))
    (c.eventually (lt_mem_nhds h))),?_⟩
  exact fun D o s => ⟨k D o (s.trans inter_subset_left),
    fun _ a _ b => lt_trans (s a).2.1 (s b).2.2⟩

theorem trim_sweep (k : IsCompact (closure (bad g I S)))
    (q : IsTotallyDisconnected (closure (bad g I S)))
    (o : IsOpen U) (front : closure (bad g I S) ∩ closure U ⊆ U)
    (offers : Offers (closure (bad g I S)) (U \ {u}) (Sweeps g I S F))
    (c : ContinuousOn g I) :
    ∃ D ⊆ U \ {u}, ∃ M, Sweep g I S F D (closure (bad g I S) ∩ (U \ {u})) M ∧
      ∀ ε > 0, ∃ D N, Sweep g I S F D (closure (bad g I S) ∩ closure D) N ∧
        OutsideAgree M N u ε ∧ D ⊆ (ball u (ε/2))ᶜ := by
  obtain ⟨ι,ct,K,Y,a⟩ := (radial_offers offers).family k q (o.sdiff isClosed_singleton) one_pos
  choose G b using fun i => (a.hold i).1 _ (a.comp i) (a.inside i)
  obtain ⟨M,s,act⟩ := place_sweeps a.op a.dis a.tail a.inside a.cover b c
  refine ⟨_,iUnion_subset a.loc,M,s,?_⟩
  intro ε pos
  let J : Set ι := {i | ¬ Y i ⊆ ball u ε}
  let D := ⋃ i : J, Y i.val
  have far : D ⊆ (ball u (ε/2))ᶜ := by
    intro y m l
    obtain ⟨i,yi⟩ := mem_iUnion.mp m
    exact i.property fun x h => mem_ball.mpr ((div_lt_div_iff_of_pos_right zero_lt_two).mp
      (((a.hold i).2 x h y yi).trans (mem_ball.mp l)))
  have cover : closure (bad g I S) ∩ closure D ⊆ ⋃ i : J, K i.val := by
    rintro v ⟨m,l⟩
    have sub : D ⊆ U := iUnion_subset fun i => (a.loc i.val).trans sdiff_subset
    have ne : v ≠ u := fun e => closure_minimal far isOpen_ball.isClosed_compl l
      (e.symm ▸ mem_ball_self (half_pos pos))
    obtain ⟨i,vk⟩ := mem_iUnion.mp (a.cover ⟨m,front ⟨m,closure_mono sub l⟩,ne⟩)
    obtain ⟨x,w,e⟩ := mem_closure_iff_nhds.mp l _ ((a.op i).mem_nhds (a.inside _ vk))
    obtain ⟨j,h⟩ := mem_iUnion.mp e
    have z : i = j.val := by_contra fun n => disjoint_left.mp (a.dis n) w h
    exact mem_iUnion.mpr ⟨j,z ▸ vk⟩
  obtain ⟨N,t,act'⟩ := place_sweeps (fun i : J => a.op i.val)
    (fun _ _ n => a.dis (Subtype.val_injective.ne n))
    (fun ε p => Subtype.val_injective.tendsto_cofinite.eventually (a.tail ε p))
    (fun i => a.inside i.val) cover (fun i => b i.val) c
  refine ⟨D,N,t,?_,far⟩
  intro x n
  by_cases z : x.2 ∈ ⋃ i, Y i
  · obtain ⟨i,h⟩ := mem_iUnion.mp z
    have w : i ∈ J := fun e => n (e ((stays_in_patch (b i).outside).mpr h) |>
      fun l => show (M x).2 ∈ ball u ε by rwa [act i _ h])
    exact (act i _ h).trans (act' ⟨i,w⟩ _ h).symm
  exact (s.outside _ z).trans (t.outside _ fun v => z (iUnion_subset
    (fun i : J => subset_iUnion Y i.val) v)).symm

end
end Tame.Level

end
