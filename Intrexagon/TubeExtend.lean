module

public import Intrexagon.TubeProject

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {E : Sphere ≃ₜ World} {F G : Domain → R3} {x y : R3} {u v z : Plane} {s t : T}
  {b r : ℝ}
variable {p q : Domain} {f : R3 → ℝ} {A : Coat.Layer f}

def layerMap (F : Domain → R3) (A : Coat.Layer f) (p : Domain) :=
  Coat.cut A (angles F) (coords p) (offset p)

def widen (F : Domain → R3) (A : Coat.Layer f) (p : Domain) :=
  if ‖p.2‖ ≤ 1 then F p else layerMap F A p

theorem layerMap_cont (k : Coat.Full A (angles F)) : ContinuousOn (layerMap F A) jacket := by
  have c := k.c.comp_continuousOn coords_cont
  have d : Continuous offset :=
    (continuous_snd.norm.sub continuous_const).min continuous_const
  exact A.c.comp (c.prodMk (d.continuousOn.mul (A.cd.comp_continuousOn c)))
    (fun _ m => k.data _ (offset_mem m))

theorem layerMap_agrees (k : Coat.Full A (angles F)) (h : ‖p.2‖ = 1) : layerMap F A p = F p := by
  have e : offset p = 0 := by simp [offset,h]
  rw [layerMap,e,k.start,angles,coords,azimuth_eq (h.symm ▸ zero_lt_one),h,inv_one,one_smul]

theorem widen_cont (t : Lining F) (k : Coat.Full A (angles F)) : Continuous (widen F A) :=
  continuous_if_le continuous_snd.norm continuous_const t.cont (layerMap_cont k)
    fun _ h => (layerMap_agrees k h).symm

theorem widen_agrees (F : Domain → R3) (A : Coat.Layer f) : EqOn (widen F A) F Tube :=
  fun _ m => ite_eq_left m

theorem widen_out (k : Coat.Full A (angles F)) (i : p ∈ jacket) :
    widen F A p = Coat.cut A (angles F) (coords p) (offset p) := by
  rcases (show 1 ≤ ‖p.2‖ from i).eq_or_lt with h|h
  · exact (widen_agrees F A h.ge).trans (layerMap_agrees k h.symm).symm
  exact ite_eq_right h.not_ge

theorem widen_inj (t : Lining F) (k : Coat.Full A (angles F))
    (b : ∀ x, f x < 0 ↔ x ∈ F '' OpenTube) : InjOn (widen F A) DoubleTube := by
  have n {x y : Domain} (h : x ∈ OpenTube) (j : y ∈ jacket) : widen F A x ≠ widen F A y := by
    intro l
    rw [widen_agrees F A (open_tube h),widen_out k j] at l
    have u := (b _).mpr (mem_image_of_mem F h)
    rw [l] at u
    exact u.not_ge (k.nonneg (offset_mem j))
  intro x i y j e
  rcases lt_or_ge ‖x.2‖ 1 with r|r <;> rcases lt_or_ge ‖y.2‖ 1 with s|s
  · rw [widen_agrees F A r.le,widen_agrees F A s.le] at e
    exact t.inj r.le s.le e
  · exact (n r s e).elim
  · exact (n s r e.symm).elim
  rw [widen_out k r,widen_out k s] at e
  obtain ⟨u,v⟩ := k.unique (offset_mem r) (offset_mem s) e
  rw [offset_eq i,offset_eq j] at v
  exact coords_unique r s u (sub_left_inj.mp v)

theorem widen_open (k : Coat.Full A (angles F))
    (b : ∀ x, f x < 0 ↔ x ∈ F '' OpenTube) (o : IsOpen (F '' OpenTube)) :
    IsOpen (widen F A '' OpenDouble) := by
  have e : widen F A '' OpenDouble = A.E.symm ⁻¹' (F '' OpenTube) := by
    ext x
    rw [mem_preimage,← b]
    constructor
    · rintro ⟨p,m,rfl⟩
      rcases lt_or_ge ‖p.2‖ 1 with h|h
      · rw [widen_agrees F A h.le]
        by_contra! l
        have q := A.keeps _ l
        rw [A.E.apply_symm_apply] at q
        exact q.not_gt ((b _).mpr (mem_image_of_mem _ h))
      rw [widen_out k h]
      exact k.inward (offset_lt h m)
    intro i
    rcases lt_or_ge (f x) 0 with r|r
    · obtain ⟨y,h,rfl⟩ := (b _).mp r
      exact ⟨y,show ‖y.2‖ < 2 by linarith [show ‖y.2‖ < 1 from h],widen_agrees F A (open_tube h)⟩
    obtain ⟨u,s,j,l⟩ := k.fills r i
    obtain ⟨p,r,m,z,t⟩ := realize u j
    exact ⟨p,m,by rw [widen_out k r,z,t,l]⟩
  rw [e]
  exact o.preimage A.E.symm.continuous

theorem Lining.extension (t : Lining F) : ∃ G, Continuous G ∧ InjOn G DoubleTube ∧
    IsOpen (G '' OpenDouble) ∧ EqOn G F Tube ∧ Wall G := by
  obtain ⟨f,_,b,A,k⟩ := t.layer
  have e := widen_agrees F A
  obtain ⟨g,p,j⟩ := t.pl.wall
  exact ⟨_,widen_cont t k,widen_inj t k b,widen_open k b t.opened,e,g,p,
    fun s z h => (e (skin_tube h)).trans (j s z h)⟩

end
end Tame.Subdivision

end
