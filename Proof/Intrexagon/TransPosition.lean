module

public import Intrexagon.TransShield

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Transverse
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section

variable {U V S T A B : Set R3} {x y v : R3} {E : R3 ≃ₜ R3}

def Cross (S T : Set R3) := ∀ x ∈ S ∩ T, At S T x x

theorem At.chart (q : At S T x x) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E x = 0 ∧
      ∀ᶠ z in 𝓝 x, (z ∈ S ↔ (E z).1 = 0) ∧ (z ∈ T ↔ (E z).2.1 = 0) := by
  obtain ⟨G,p,t,k⟩ := q
  have u : Tendsto (fun z => z-x) (𝓝 x) (𝓝 0) := by
    have c : Continuous (fun z => z-x) := continuous_id.sub continuous_const
    simpa only [sub_self] using c.tendsto x
  refine ⟨(Homeomorph.subRight x).trans G,(shift_pl x).trans p,
    (congrArg G (sub_self _)).trans t,?_⟩
  filter_upwards [u.eventually k] with z m
  rw [sub_add_cancel] at m
  exact m

theorem At.change (q : At S T x x)
    (a : ∀ᶠ z in 𝓝 x, z ∈ S ↔ z ∈ A) (b : ∀ᶠ z in 𝓝 x, z ∈ T ↔ z ∈ B) :
    At A B x x := by
  obtain ⟨G,p,t,k⟩ := q
  have u : Tendsto (fun z => z+x) (𝓝 0) (𝓝 x) := by
    have c : Continuous (fun z => z+x) := continuous_id.add continuous_const
    simpa only [zero_add] using c.tendsto 0
  refine ⟨G,p,t,?_⟩
  filter_upwards [u.eventually a,u.eventually b,k] with z j i m
  exact ⟨j.symm.trans m.1,i.symm.trans m.2⟩

theorem At.shift (q : At S T x y) (a : V ∈ 𝓝 y)
    (h : ∀ z ∈ V, E z = z+v) (r : x = y+v) : At S (E '' T) x x := by
  have u : Tendsto (fun z => z+y) (𝓝 0) (𝓝 y) := by
    have c : Continuous (fun z => z+y) := continuous_id.add continuous_const
    simpa only [zero_add] using c.tendsto 0
  obtain ⟨G,p,t,k⟩ := q
  refine ⟨G,p,t,?_⟩
  filter_upwards [u a,k] with z i m
  refine ⟨m.1,?_⟩
  rw [← m.2,show z+x = E (z+y) by rw [h _ i,add_assoc,r]]
  exact E.injective.mem_set_image

theorem position (p : Round S) (q : Round T) (o : IsOpen U) (l : S ∩ T ⊆ U) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ EqOn E id Uᶜ ∧ Cross S (E '' T) := by
  obtain ⟨r,t,V,f,a,m,w,h⟩ := shield (p.compact.inter_right q.compact.isClosed) o l
  have b : T \ V ⊆ Sᶜ := fun _ e n => e.2 (m ⟨n,e.1⟩)
  obtain ⟨δ,j,k⟩ := (q.compact.diff a).exists_thickening_subset_open p.compact.isClosed.isOpen_compl b
  obtain ⟨v,g,i⟩ := (generic_at p q).exists_mem_open isOpen_ball
    ⟨0,mem_ball_self (lt_min t j)⟩
  rw [mem_ball,dist_zero_right,lt_min_iff] at i
  obtain ⟨E,u,e,d,z,_⟩ := w.translate h t i.1
  refine ⟨E,u,e,?_⟩
  rintro _ ⟨s,y,c,rfl⟩
  have yv : y ∈ V := by
    by_contra n
    exact k (mem_thickening_iff.mpr ⟨y,⟨c,n⟩,(z _).trans_lt i.2⟩) s
  exact (g _ s y c (by rw [d _ yv,add_sub_cancel_left])).shift (a.mem_nhds yv) d (d _ yv)

theorem fixed_germ (h : EqOn E id Uᶜ) (m : x ∉ closure U) (S : Set R3) :
    ∀ᶠ z in 𝓝 x, z ∈ E '' S ↔ z ∈ S := by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds m] with z n
  have e : E z = z := h (show z ∉ U from fun k => n (subset_closure k))
  exact ⟨by rintro ⟨y,l,t⟩; rwa [← E.injective (t.trans e.symm)],fun b => ⟨z,b,e⟩⟩

end
end Tame.Transverse

namespace Tame.Poly
open Set WeakSakuma

theorem Round.image {S : Set R3} {E : R3 ≃ₜ R3} (p : Round S) (h : PL.Both E) : Round (E '' S) := by
  have w : Form S E := h.1 _ p.compact
  obtain ⟨f,a⟩ := p
  exact ⟨E ∘ f,E.continuous.comp_continuousOn a.cont,E.injective.injOn.comp a.inj (mapsTo_univ _ _),
    w.comp a.pl a.sub,by rw [image_comp,a.eq]⟩

end Tame.Poly

end
