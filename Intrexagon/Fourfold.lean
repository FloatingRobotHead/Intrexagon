module

public import Intrexagon.StraightReach

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Section
noncomputable section

variable {a b c d p t i j x h u : ℝ} {J : Camera} {K : Knot} {m : Mode} {V U : Pt}

theorem full_side {x' : Pt} (B : OrdinaryFull J K p d b)
    (l : ∀ᶠ i in 𝓝 b, det V (proj J K p i - U) = 0)
    (g : 0 < det V x') : ∃ᶠ j in 𝓝 d, 0 < det V (proj J K p j - U) := by
  obtain ⟨v,w,ε,W,cv,cw,_,cg,y⟩ := B x'
  have z : Continuous (det V) := by unfold det; fun_prop
  have k := (z.continuousAt.tendsto.comp cg).eventually (lt_mem_nhds g)
  apply frequently_iff.mpr
  intro S s
  obtain ⟨n,⟨⟨⟨e,pos,a⟩,r⟩,m⟩⟩ := (((k.and y).and (cw.eventually l)).and (cv.eventually s)).exists
  refine ⟨v n,m,?_⟩
  rw [a,add_sub_right_comm,det_right_form,map_add,map_smul,smul_eq_mul,
    ← det_right_form,← det_right_form,r,zero_add]
  exact mul_pos pos e

theorem Interlace.land (r : Interlace J K p a b c d)
    (F : OrdinaryFull J K p a c) (s : Reaches J K p a c h V)
    (e : proj J K p d = proj J K p c) (mx : x ∈ Ioo a c)
    (pos : 0 < det V (proj J K p x - proj J K p c))
    (z : safe (alt J K p c) (alt J K p d) h u) :
    ∀ᶠ j in 𝓝 d, 0 < det V (proj J K p j-proj J K p c) →
      det (proj J K p x-proj J K p c) (proj J K p j-proj J K p c) ≠ 0 →
      Minor.HasCertificate K := by
  filter_upwards [s.landing r.second.low e pos z,Ioo_mem_nhds r.order.kl r.order.lp,
    (r.second.low.near tendsto_const_nhds tendsto_id).1] with j a l f b n
  obtain ⟨i,mi,y,g⟩ := a b n
  exact r.first.from_chord F le_rfl le_rfl l.1 l.2 r.order.pi
    (fun _ q => r.live _ (Icc_subset_Icc_right r.order.kl.le q)) f
    (Ioo_subset_Icc_self mi) (Ioo_subset_Icc_self mx) y g

theorem LineLaw.fourfold (w : LineLaw J K p m) : Fourfold J K p m := by
  intro a b c d r e o F B
  by_contra no
  obtain ⟨V,n,seg⟩ := r.axis w no o F B
  obtain ⟨W,nz,line,x,mx,hx⟩ := r.first.orient_axis w o
    (r.order.ij.trans r.order.jk) n seg
  obtain ⟨y,my,hy,ne⟩ := r.second_angle w o mx hx
  obtain ⟨h,dh,hb⟩ := exists_between r.second.lt
  have s := r.reaches w o e hb nz line
  rw [e] at line
  have q := full_side B line hx
  obtain ⟨u,z⟩ := choose_safe (alt J K p c) dh
  have a' := r.second.same.trans e
  obtain ⟨j,⟨p',l⟩,m⟩ := ((q.and_eventually (r.land F s a' mx hx z)).and_eventually
    (r.land F s a' my hy z)).exists
  have g :
    det (proj J K p x-proj J K p c) (proj J K p j-proj J K p c) = 0 := by_contra fun h => no (l p' h)
  have k :
    det (proj J K p y-proj J K p c) (proj J K p j-proj J K p c) = 0 := by_contra fun h => no (m p' h)
  have non : proj J K p j-proj J K p c ≠ 0 := fun h => p'.ne' (by rw [h]; simp [det])
  exact ne (det_chain non (det_rev g) (det_rev k))

theorem Regular.fourfold (v : Regular J K p t m) (w : Listed J K p m) : Fourfold J K p m :=
  (v.lines w).fourfold

theorem Interlace.guard (r : Interlace J K p a b c d)
    (v : Regular J K p t m) (w : Listed J K p m) (q : LevelChoices J K p m)
    (F : CompletePair J K p m a c) (B : StraddleB J K p m b d) :
    Minor.HasCertificate K := r.full_active v w q (v.fourfold w) F B

end
end Tame.Level

end
