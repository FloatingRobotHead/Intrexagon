module

public import Intrexagon.OrientationOpen

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
noncomputable section
variable {x y z v : R3} {U V D : Set R3} {A B : Piece} {P : Set Piece} {L : Test} {T : Set Test}
  {f g : R3 → R3} {r t s : ℝ}

def NearSign (f : R3 → R3) (z : R3) (s : ℝ) := ∃ U ∈ 𝓝 z, HasSign f U s

theorem NearSign.unique (c : ContinuousOn f D) (w : Form D f) (j : D ∈ 𝓝 z)
    (a : NearSign f z s) (b : NearSign f z t) : s = t := by
  obtain ⟨U,m,h⟩ := a
  obtain ⟨V,n,k⟩ := b
  obtain ⟨x,⟨⟨p,q⟩,_⟩,A,e⟩ := regular c w (inter_mem m n) j
  exact (h _ p A e).symm.trans (k _ q A e)

theorem propagate {D : Set R3} {R : R3 → ℝ → Prop}
    (j : IsPreconnected D) (a : ∀ x ∈ D, ∃ s, R x s)
    (b : ∀ x ∈ D, ∀ s t, R x s → R x t → s = t)
    (c : ∀ x ∈ D, ∀ s, R x s → ∀ᶠ y in 𝓝[D] x, R y s)
    (h : x ∈ D) (k : y ∈ D) (l : R x s) (m : R y t) : s = t := by
  choose! d e using a
  have p (x) (h : x ∈ D) : ∀ᶠ y in 𝓝[D] x, d x = d y := by
    filter_upwards [c x h _ (e x h),self_mem_nhdsWithin] with y u v
    exact b y v _ _ u (e y v)
  rw [b x h _ _ l (e x h),b y k _ _ m (e y k)]
  exact j.induction₂ (fun x y => d x = d y) p
    (fun _ _ _ _ _ _ u v => u.trans v) (fun _ _ _ _ u => u.symm) h k

theorem chart (c : ContinuousOn f D) (w : Form D f) (i : InjOn f D) (o : IsOpen D)
    (j : Convex ℝ D) (m : D.Nonempty) : ∃ s, s ≠ 0 ∧ HasSign f D s := by
  obtain ⟨z,h⟩ := m
  obtain ⟨u,⟨p,_⟩,A,e⟩ := regular c w (o.mem_nhds h) (o.mem_nhds h)
  have t (x) (a : x ∈ D) (B : Piece) (b : f =ᶠ[𝓝 x] ⇑B) :
      detSign A ≠ 0 ∧ detSign B = detSign A := by
    obtain ⟨U,g,k,l⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds p) e)
    obtain ⟨V,g',k',l'⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds a) b)
    obtain ⟨P,fin,cover⟩ := w
    have w : Form D f := ⟨_,fin,cover⟩
    obtain ⟨T,F,J⟩ := tests fin
    obtain ⟨v,r,y,q,n⟩ := clean_segment F k ⟨_,l⟩ k' ⟨_,l'⟩
    have sub := j.segment_subset (g r).1 (g' q).1
    have N (z) (d : z ∈ segment ℝ v y) := o.mem_nhds (sub d)
    have d (z) (u : z ∈ segment ℝ v y) : ∃ s, s ≠ 0 ∧ NearSign f z s :=
      local_sign fin c i cover J (N z u) (n z u)
    have L := left_mem_segment ℝ v y
    have R := right_mem_segment ℝ v y
    obtain ⟨s,ne,sg⟩ := d v L
    obtain ⟨t,_,tg⟩ := d y R
    have l := propagate (R := NearSign f) (convex_segment v y).isPreconnected
      (fun z m => (d z m).imp fun _ h => h.2)
      (fun z m _ _ => NearSign.unique c w (N z m)) (by
        rintro z m s ⟨E,u,a⟩
        exact eventually_nhdsWithin_of_eventually_nhds (by
          filter_upwards [eventually_eventually_nhds.mpr (eventually_mem_set.mpr u)] with y t
          exact ⟨E,t,a⟩)) L R sg tg
    obtain ⟨B₁,u₁,v₁⟩ := sg
    obtain ⟨B₂,u₂,v₂⟩ := tg
    rw [v₁ _ (mem_of_mem_nhds u₁) A (by
      filter_upwards [k.mem_nhds r] with z t; exact (g t).2),
      v₂ _ (mem_of_mem_nhds u₂) B (by
      filter_upwards [k'.mem_nhds q] with z t; exact (g' t).2)]
    exact ⟨ne,l.symm⟩
  exact ⟨_,(t u p A e).1,fun x a B b => (t x a B b).2⟩

end
end Tame.Orientation

end
