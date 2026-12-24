module

public import Intrexagon.TurnFactor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Turn
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial
noncomputable section

variable {S : Set Domain} {a p q : Strip} {r : ℝ}

theorem linked_in_ball (s : S ⊆ Tube) (small : r ≤ 1/4)
    (ok : ball a r ⊆ safe S) (hp : p ∈ ball a r) (hq : q ∈ ball a r)
    (ne : q.1 ≠ p.1) : Linked S p q := by
  have d : dist q p ≤ dist q a + dist p a := dist_triangle_right q p a
  have e : |q.1-p.1| ≤ dist q p := by
    rw [← Real.dist_eq,Prod.dist_eq]
    exact le_max_left _ _
  have size : |q.1-p.1| < 1/2 := by linarith [mem_ball.mp hp,mem_ball.mp hq]
  apply Link.linked _ s
  exact ⟨size,ne,fun u hu => ok ((convex_ball a r).add_smul_sub_mem hp hq hu)⟩

theorem linked_near (c : IsClosed S) (s : S ⊆ Tube) (ha : a ∈ safe S) :
    ∀ᶠ p in 𝓝 a, Linked S a p ∧ Linked S p a := by
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (safe_open c) a ha
  let b := min r (1/4)
  have pb : 0 < b := lt_min hr (by norm_num)
  have sb : b ≤ 1/4 := min_le_right _ _
  have sub : ball a b ⊆ safe S := (ball_subset_ball (min_le_left _ _)).trans h
  have a0 : a ∈ ball a b := mem_ball_self pb
  let q : Strip := (a.1+b/2,a.2)
  have hq : q ∈ ball a b := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    change dist (a.1+b/2) a.1 < b ∧ dist a.2 a.2 < b
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos pb),dist_self]
    exact ⟨half_lt_self pb,pb⟩
  have qn : q.1 ≠ a.1 := by dsimp [q]; linarith
  filter_upwards [ball_mem_nhds a pb] with p hp
  by_cases e : p.1 = a.1
  · have qp := show q.1 ≠ p.1 by rw [e]; exact qn
    exact ⟨(linked_in_ball s sb sub a0 hq qn).join s (linked_in_ball s sb sub hq hp qp.symm),
      (linked_in_ball s sb sub hp hq qp).join s (linked_in_ball s sb sub hq a0 qn.symm)⟩
  exact ⟨linked_in_ball s sb sub a0 hp e,linked_in_ball s sb sub hp a0 (Ne.symm e)⟩

theorem linked_connected (c : IsClosed S) (s : S ⊆ Tube)
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → Strip}
    (cf : Continuous f) (safe_f : ∀ t, f t ∈ safe S) (x y : X) :
    Linked S (f x) (f y) := by
  let A := {t | Linked S (f x) (f t)}
  have times (t : X) : ∀ᶠ u in 𝓝 t, Linked S (f t) (f u) ∧ Linked S (f u) (f t) :=
    (cf.tendsto t).eventually (linked_near c s (safe_f t))
  have op : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro t (ht : Linked S _ _)
    exact (times t).mono (fun _ hu => ht.join s hu.1)
  have co : IsClosed A := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact (times t).mono (fun u hu (a : Linked S (f x) (f u)) => ht (a.join s hu.2))
  have all : univ ⊆ A := isPreconnected_univ.subset_isClopen ⟨co,op⟩
    ⟨x,mem_univ _,Linked.refl s (safe_f x)⟩
  exact all (mem_univ y)

theorem descend {f : Strip → ℂ} (h : Leg S p q f) (s : S ⊆ Tube)
    (one : q.1 = p.1 + 1) (same : q.2 = p.2) :
    ∃ g : Domain → ℂ, ContinuousOn g S ∧ (∀ a ∈ S, g a ≠ 0) ∧
      (∀ a ∈ S, ‖a.2‖ = 1 → g a = project a.2) := by
  have a : modOne p.1 = modOne q.1 := by
    rw [one,modOne_add,show modOne 1 = 0 by simpa using modOne_integer 1,add_zero]
  have loop : wrap p = wrap q := Prod.ext a same.symm
  choose j hj using wrap_onto
  let g := f ∘ j
  have back (y : Strip) : g (wrap y) = f y := by
    have k := hj (wrap y)
    have m : modOne y.1 = modOne (j (wrap y)).1 := congrArg Prod.fst k.symm
    have e : (j (wrap y)).2 = y.2 := congrArg (fun v : Domain => v.2) k
    obtain ⟨n,en⟩ := lift_unique m
    exact (congrArg f (show j (wrap y) = (y.1+n,y.2) from Prod.ext en e)).trans (h.periodic y n)
  refine ⟨g,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := wrap_onto x
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt,← wrap_open.map_nhds_eq (wrap_cont.continuousAt (x := y)),
      tendsto_map'_iff,show g ∘ wrap = f from funext back,back]
    exact h.closed_continuous s loop hx
  · intro x hx
    obtain ⟨y,rfl⟩ := wrap_onto x
    rw [back]
    exact h.nonzero y hx
  · intro x hx hz
    obtain ⟨y,rfl⟩ := wrap_onto x
    have pq : pitch p y - pitch q y = 1 := by
      rw [pitch,pitch,one,← sub_sub,Int.floor_sub_one]
      omega
    rw [back,h.edge _ hx hz,pq,zpow_one]
    rfl

theorem Linked.to_rim (s : S ⊆ Tube) (h : Linked S p q)
    (one : q.1 = p.1 + 1) (same : q.2 = p.2) :
    ∃ g : Domain → Z, ContinuousOn g S ∧ (∀ a ∈ S, ‖g a‖ = 1) ∧
      (∀ a ∈ S, ‖a.2‖ = 1 → g a = a.2) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨g,cg,ng,bg⟩ := descend h s one same
  let v := project.symm ∘ g
  have cv : ContinuousOn v S := project.symm.continuous.comp_continuousOn cg
  have nv (a : Domain) (ha : a ∈ S) : ‖v a‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (project.symm.map_ne_zero_iff.mpr (ng a ha))
  refine ⟨fun a => ‖v a‖⁻¹ • v a,(cv.norm.inv₀ nv).smul cv,?_,?_⟩
  · intro a ha
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (nv a ha)]
  · intro a ha b
    simp [v,bg a ha b,b]

theorem to_rim (c : IsClosed S) (s : S ⊆ Tube)
    {f : I → Strip} (cf : Continuous f) (hf : ∀ t, f t ∈ safe S)
    (one : (f 1).1 = (f 0).1 + 1) (same : (f 1).2 = (f 0).2) :
    ∃ g : Domain → Z, ContinuousOn g S ∧ (∀ a ∈ S, ‖g a‖ = 1) ∧
      (∀ a ∈ S, ‖a.2‖ = 1 → g a = a.2) :=
  (linked_connected c s cf hf 0 1).to_rim s one same

end
end Tame.Turn

end
