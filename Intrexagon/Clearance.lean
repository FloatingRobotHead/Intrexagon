module

public import Intrexagon.PreparedTip
public import Intrexagon.SeparateTip

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {X E H T U : Set Z} {u : Z} {r : ℝ} {G N : Z ≃ₜ Z}

structure Clearance (u : Z) (X E T : Set Z) (r : ℝ) (G : Z ≃ₜ Z) : Prop where
  approx : PL.Made G
  support : Tip.Supported G u r
  cut : G u ∉ E
  stays : ∀ x ∈ X, G x ∈ E → G x = x ∧ (x ∈ T → Engulf.Germ G x)

theorem skip_bump (t : Graph.Thin T) (o : IsOpen U) (m : u ∈ U) :
    ∃ N : Z ≃ₜ Z, PL.Made N ∧ (∀ y ∉ U, N y = y) ∧ N u ∉ T := by
  have b : 0 < buffer Uᶜ u := buffer_pos (by rw [o.isClosed_compl.closure_eq]; exact not_not.mpr m)
  let Q : ℝ → Z := fun s => u + buffer Uᶜ u • (s,(0:ℝ))
  have c : Continuous Q := by unfold Q; fun_prop
  let a := (1:ℝ)/4
  have p : 0 < a := by unfold a; norm_num
  have z : ¬ Q '' Icc 0 a ⊆ T := by
    intro h
    have e := t.disconnected _ h (isPreconnected_Icc.image _ c.continuousOn)
      (mem_image_of_mem Q (left_mem_Icc.mpr p.le)) (mem_image_of_mem Q (right_mem_Icc.mpr p.le))
    have w := congrArg Prod.fst e
    simp only [Q,Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_zero,add_zero] at w
    exact (mul_pos b p).ne (by linarith)
  obtain ⟨_,⟨s,ms,rfl⟩,n⟩ := not_subset.mp z
  have l : ‖(s,(0:ℝ))‖ < 1/2 := by
    rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg ms.1,norm_zero,max_lt_iff]
    exact ⟨ms.2.trans_lt (by unfold a; norm_num),by norm_num⟩
  obtain ⟨N,g,e,y⟩ := inward o l
  exact ⟨N,g,e,fun w => n (by rw [(y _ m).1] at w; exact w)⟩

theorem Clearance.skip (g : Clearance u X E T r G)
    (t : Graph.Thin T) (k : IsCompact E) (p : 0 < r) :
    ∃ N, Clearance u X E T r N ∧ N u ∉ T := by
  have y : G u ∈ ball u r := g.support.stays ((dist_self _).trans_lt p)
  obtain ⟨U,o,b,s⟩ := normal_exists_closure_subset (isClosed_singleton (x := G u))
    (isOpen_ball.inter k.isClosed.isOpen_compl) (singleton_subset_iff.mpr ⟨y,g.cut⟩)
  obtain ⟨N,n,w,z⟩ := skip_bump t o (b (mem_singleton _))
  have st (x) (m : x ∈ E) : Engulf.Germ N x := by
    have e : x ∉ closure U := fun v => (s v).2 m
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds e] with a h using
      w _ (fun y => h (subset_closure y))
  have old (x) (a : N x ∈ E) : x ∈ E := (N.injective (st _ a).here) ▸ a
  refine ⟨G.trans N,⟨g.approx.trans n,?_,fun a => g.cut (old _ a),?_⟩,z⟩
  · intro x l
    rw [Homeomorph.trans_apply,g.support _ l]
    exact w _ fun v => l.not_gt (s (subset_closure v)).1
  intro x m e
  have v := old _ e
  obtain ⟨a,j⟩ := g.stays _ m v
  exact ⟨((st _ v).here).trans a,fun h => (j h).join (st _ (a ▸ v))⟩

theorem clear_convex (c : Convex ℝ H) (big : (interior H).Nonempty)
    (a : u ∈ X) (sub : X ⊆ H) (h : ∀ᶠ v in 𝓝 u, v ∈ E → v ∉ interior H)
    (t : Graph.Thin T) (p : 0 < r) :
    ∃ G, Clearance u X E T r G := by
  obtain ⟨G,U,g,_,m,b,s,z,q⟩ := inward_hull c big (sub a) t (inter_mem (ball_mem_nhds u p) h)
  have d : U ⊆ ball u r := fun _ v => (b (subset_closure v)).1
  have sup : Tip.Supported G u r := fun x a => z _ (fun e => a.not_gt (d e))
  have good (x) (a : x ∈ X) (n : x ∈ U) : G x ∉ E := by
    have y : G x ∈ U := by_contra fun k => k (by rw [G.injective (z _ k)]; exact n)
    exact fun e => (b (subset_closure y)).2 e (q _ n (sub a))
  refine ⟨G,g,sup,good _ a m,?_⟩
  intro x w e
  have n := fun y => good x w y e
  refine ⟨z _ n,fun h => ?_⟩
  have l : x ∉ closure U := fun y => n (s x h y)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds l] with v k using z _ (fun q => k (subset_closure q))

theorem clear_straight (cut : Tip.SoleTip X u) (a : u ∈ X)
    (meet : X ∩ E ⊆ {u}) (k : IsCompact U) (c : IsConnected U)
    (more : ∃ v ∈ U, v ≠ u) (m : u ∈ U) (edge : U ∩ X ⊆ {u})
    (near : ∀ᶠ v in 𝓝 u, v ∈ E → v ∈ U) (T : Set Z) (p : 0 < r) :
    ∃ G, Clearance u X E T r G := by
  obtain ⟨d,l,s⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨N,g,b,f⟩ := Tip.separate k c.2 m more cut edge (min d r) (lt_min l p)
  have off (x) (v : x ∈ X) (e : N.symm x ∈ E) : False := by
    have m : N.symm x ∈ ball u d := by
      by_contra n
      have z : N.symm x = x :=
        (b _ ((min_le_left _ _).trans (not_lt.mp n))).symm.trans (N.apply_symm_apply _)
      have y : x = u := meet ⟨v,z ▸ e⟩
      exact n (by rw [z,y]; exact mem_ball_self l)
    exact f _ (s m e) (by rwa [N.apply_symm_apply])
  exact ⟨N.symm,g.symm,fun _ z => b.symm _ ((min_le_right _ _).trans z),
    fun e => off u a e,fun _ m e => (off _ m e).elim⟩

end
end Tame.Clear

end
