module

public import Intrexagon.Annuli

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn Function PL
noncomputable section

variable {A B : Set Strip} {u : Z} {d : Speed A B u} {e : ℝ}

theorem Barriers.bounds (b : Barriers e) (d : Speed A B u) :
    ∃ V : ℕ → ℝ, (∀ i, 0 ≤ V i) ∧ Tendsto V atTop (𝓝 0) ∧
      ∀ i p, b.localTime u i p ≠ e → d.v p ≤ V i := by
  have maxV (n : ℕ) : ∃ p ∈ closedBall u (b.r n), IsMaxOn d.v (closedBall u (b.r n)) p :=
    (isCompact_closedBall u (b.r n)).exists_isMaxOn ⟨u,mem_closedBall_self (b.pos n).le⟩
      d.cont.continuousOn
  choose p m h using maxV
  let V : ℕ → ℝ
    | 0 => d.M
    | n+1 => d.v (p n)
  refine ⟨V,?_,?_,?_⟩
  · rintro (_|n)
    · exact d.pos.le
    exact d.nn _
  · have cv : Tendsto p atTop (𝓝 u) := by
      apply Metric.tendsto_nhds.mpr
      intro ε pe
      filter_upwards [b.zero.eventually (gt_mem_nhds pe)] with n hn
      exact (mem_closedBall.mp (m n)).trans_lt hn
    have w := (d.cont.tendsto u).comp cv
    rw [d.zero] at w
    exact (tendsto_add_atTop_iff_nat 1).mp (show Tendsto (fun n => V (n+1)) atTop (𝓝 0) from w)
  rintro (_|n) x k
  · exact d.bd _
  have a : dist x u ∈ b.band (n+1) := by_contra (fun ne => k (b.outside ne))
  exact h n (mem_closedBall.mpr a.2.le)

theorem Barriers.separate (b : Barriers e) (u : Z)
    {V : ℕ → ℝ} {F : ℕ → Strip ≃ₜ Strip} (cv : Tendsto V atTop (𝓝 0))
    (out : ∀ i x, b.localTime u i x.2 = e → F i x = x)
    (ht : ∀ i x, dist (F i x).1 x.1 ≤ V i) : Separate (b.shell u) F := by
  have fix (i) (x : Strip) (n : x ∉ b.shell u i) : F i x = x :=
    out i x (b.outside n)
  refine ⟨b.disjoint u,fix,?_⟩
  intro ε pos
  obtain ⟨N,w⟩ := eventually_atTop.mp (b.zero.eventually (gt_mem_nhds (half_pos pos)))
  filter_upwards [eventually_gt_atTop N,cv.eventually (gt_mem_nhds pos)] with i ni vi x
  by_cases m : x ∈ b.shell u i
  · have z := region_preserved (fix i) m
    have a := (b.order ni z).trans_le (le_of_lt (w N le_rfl))
    have c := (b.order ni m).trans_le (le_of_lt (w N le_rfl))
    rw [Prod.dist_eq]
    refine max_lt ((ht i x).trans_lt vi) ?_
    apply (dist_triangle_right _ _ u).trans_lt
    linarith
  rw [fix _ _ m,dist_self]
  exact pos

theorem Barriers.pass (b : Barriers e) (h : Detour d) (ca : IsCompact A) (cb : IsCompact B) :
    ∃ H : Strip ≃ₜ Strip, Made H ∧ (∀ x ∈ B, H x = x) ∧
      ∀ a ∈ A, H (d.fall a e) = h.travel a (wave (dist a.2 u)) := by
  obtain ⟨V,nn,cv,bd⟩ := b.bounds d
  choose F g act fix out ht using fun i => (b.profile u i).pass h ca cb (bd i) (nn i)
  have sep := b.separate u cv out ht
  obtain ⟨H,k,onS,off⟩ := sep.assemble g
  refine ⟨H,k,?_,?_⟩
  · intro x hx
    by_cases hit : ∃ i, x ∈ b.shell u i
    · obtain ⟨i,m⟩ := hit
      exact (onS i x m).trans (fix i x hx)
    exact off x (not_exists.mp hit)
  intro a ha
  by_cases hit : ∃ i, dist a.2 u ∈ b.band i
  · obtain ⟨i,m⟩ := hit
    rw [onS i _ (show d.fall a e ∈ b.shell u i from m),act i _ ha,b.inside u m]
  rw [off (d.fall a e) (not_exists.mp hit),← h.fixed_time a e b.edge.out]
  by_cases n : a.2 = u
  · rw [h.fixed_axis _ _ n,h.fixed_axis _ _ n]
  have stop : wave (dist a.2 u) = e :=
    by_contra (fun ne => hit (b.covers (dist_pos.mpr n) ne))
  rw [stop]

theorem Detour.extend (h : Detour d) (ca : IsCompact A) (cb : IsCompact B) :
    ∃ G : Strip ≃ₜ Strip, Made G ∧ (∀ x ∈ B, G x = x) ∧ ∀ a ∈ A, G a = d.fall a 1 := by
  obtain ⟨b₀⟩ := barriers (show Edge 0 from Or.inl rfl)
  obtain ⟨b₁⟩ := barriers (show Edge 1 from Or.inr rfl)
  obtain ⟨F,f,p,x⟩ := b₀.pass h ca cb
  obtain ⟨H,g,q,y⟩ := b₁.pass h ca cb
  refine ⟨F.trans H.symm,f.trans g.symm,?_,?_⟩
  · intro z hz
    rw [Homeomorph.trans_apply,p z hz]
    exact H.symm_apply_eq.mpr (q z hz).symm
  intro a ha
  rw [Homeomorph.trans_apply,H.symm_apply_eq,y a ha]
  simpa only [Speed.fall,zero_mul,sub_zero,Prod.mk.eta] using x a ha

theorem separate_halves (ca : IsCompact A) (cb : IsCompact B) (meet : MeetAt A B u)
    (ord : OrderedAt A B u) (no : NoRay A B) :
    ∃ (G : Strip ≃ₜ Strip) (d : Speed A B u), Made G ∧ (∀ x ∈ B, G x = x) ∧
      (∀ a ∈ A, G a = d.fall a 1) ∧ Stack.Under (G '' A) B := by
  obtain ⟨d⟩ := speed_exists ca cb ord
  obtain ⟨h⟩ := d.detour ca cb meet no
  obtain ⟨G,g,f,m⟩ := h.extend ca cb
  refine ⟨G,d,g,f,m,?_⟩
  have e : EqOn G (fun a => d.fall a 1) A := fun _ a => m _ a
  rw [e.image_eq]
  exact d.end_order ord

end
end Tame.Flow

end
