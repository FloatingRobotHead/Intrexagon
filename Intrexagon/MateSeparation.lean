module

public import Intrexagon.RayHeight

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

variable {J : Camera} {K : Knot} {p t x z : ℝ}

theorem mixed_left (r : NoTies J K p t) (f : Faithful J) (m : AtPlane J K p t x z)
    (tp : t < p) (pt : p < t+1) (absent : ¬ Minor.HasCertificate K)
    (low : ∃ᶠ i in 𝓝[<] t, Lower J K p x z i)
    (high : ∃ᶠ i in 𝓝[<] t, Higher J K p x z i) :
    ¬ Oscillates (signal J K p) t := by
  obtain ⟨a,at',sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (inter_mem (site_pos m)
      (Ioi_mem_nhds (show p-1 < t by linarith))))
  obtain ⟨d,⟨ad,dt⟩,e,ez,md⟩ := frequently_iff.mp low (Ioo_mem_nhdsLT at')
  obtain ⟨h,⟨dh,ht⟩,y,zy,mh⟩ := frequently_iff.mp high (Ioo_mem_nhdsLT dt)
  have pd : p < d+1 := sub_lt_iff_lt_add.mp (sub (show d ∈ Ioo a t from ⟨ad,dt⟩)).2
  have v : Remote J K p t d h t x e y z :=
    ⟨r,f,dh,ht,tp,pd,md,mh,m,ez,zy,fun u hu => (sub ⟨ad.trans hu.1,hu.2⟩).1⟩
  exact v.no_osc (center _ _) absent

theorem low_both (r : NoTies J K p t) (f : Faithful J) (m : AtPlane J K p t x z)
    (tp : t < p) (pt : p < t+1) (absent : ¬ Minor.HasCertificate K)
    (low : ∃ᶠ i in 𝓝[<] t, Lower J K p x z i)
    (other : ∃ᶠ i in 𝓝[>] t, Lower J K p x z i)
    (pos : Right (signal J K p) t) : ¬ Oscillates (signal J K p) t := by
  obtain ⟨d,⟨pd,dt⟩,e,ez,md⟩ := frequently_iff.mp low
    (Ioo_mem_nhdsLT (show p-1 < t by linarith))
  have hi := ((continuous_snd.tendsto (x,z)).comp (lim_planeSites m)).eventually (lt_mem_nhds ez)
  obtain ⟨b,tb,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (inter_mem (site_pos m) (inter_mem hi (Iio_mem_nhds tp))))
  obtain ⟨h,⟨th,hb⟩,y,yz,mh⟩ := frequently_iff.mp other (Ioo_mem_nhdsGT tb)
  obtain ⟨i,im,pi⟩ := pos h th
  obtain ⟨_,ey,hp⟩ := sub (show h ∈ Ioo t b from ⟨th,hb⟩)
  change e < (planeSites J K p h).2 at ey
  rw [site_eq mh] at ey
  exact r.peak f dt hp (sub_lt_iff_lt_add.mp pd) m mh md (center _ _) ⟨i,im,pi.ne'⟩
    (fun u hu => (sub ⟨hu.1,hu.2.trans hb⟩).1) ey yz absent

theorem back_nhds (t : ℝ) : Tendsto backwards (𝓝[>] t) (𝓝[<] (backwards t)) ∧
    Tendsto backwards (𝓝[<] t) (𝓝[>] (backwards t)) := by
  exact ⟨back_cont.continuousWithinAt.tendsto_nhdsWithin back_order.mapsTo_Ioi,
    back_cont.continuousWithinAt.tendsto_nhdsWithin back_order.mapsTo_Iio⟩

theorem Lower.back {i} (a : Lower J K p x z i) :
    Lower J K.back (-p) x z (backwards i) := by
  obtain ⟨y,l,m⟩ := a
  exact ⟨y,l,back_on m⟩

theorem Higher.back {i} (a : Higher J K p x z i) :
    Higher J K.back (-p) x z (backwards i) := by
  obtain ⟨y,l,m⟩ := a
  exact ⟨y,l,back_on m⟩

theorem MateReturns.no_osc (a : MateReturns J K p t x z)
    (r : NoTies J K p t) (rev : NoTies J K.back (-p) (backwards t))
    (f : Faithful J) (m : AtPlane J K p t x z) (tp : t < p) (pt : p < t+1)
    (absent : ¬ Minor.HasCertificate K) : ¬ Oscillates (signal J K p) t := by
  have bp := back_lt_neg.mpr pt
  have pb := neg_lt_back_add.mpr tp
  have ab : ¬ Minor.HasCertificate K.back := fun k => absent k.back
  have ll := (back_nhds t).1.frequently (p := Lower J K.back (-p) x z)
  have rr := (back_nhds t).2.frequently (p := Lower J K.back (-p) x z)
  rcases a with ⟨l,r'⟩|⟨l,h⟩|⟨l,h⟩
  · rintro (left|right)
    · have pos : Left (signal J K p) t := fun _ lt => (left _ lt).2
      exact low_both rev f (back_on m) bp pb ab (ll (r'.mono fun _ u => u.back))
        (rr (l.mono fun _ u => u.back)) (back_left pos) (back_osc (Or.inl left))
    exact low_both r f m tp pt absent l r' (fun _ k => (right _ k).2) (Or.inr right)
  · exact mixed_left r f m tp pt absent l h
  · intro osc
    exact mixed_left rev f (back_on m) bp pb ab (ll (l.mono fun _ u => u.back))
      ((back_nhds t).1.frequently (h.mono fun _ u => u.back)) (back_osc osc)

theorem MateReturns.finish (a : MateReturns J K p t x z)
    (r : NoTies J K p t) (rev : NoTies J K.back (-p) (backwards t))
    (f : Faithful J) (m : AtPlane J K p t x z) (tp : t < p) (pt : p < t+1)
    (absent : ¬ Minor.HasCertificate K) (both : t ∈ bothSet (signal J K p)) :
    (∃ L : View.Form, View.Separates K t L) ∧ View.Returns K t p :=
  ⟨separate m both (a.no_osc r rev f m tp pt absent),(returns_iff f m).mp a⟩

end
end Tame.Level

end
