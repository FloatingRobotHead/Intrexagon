module

public import Intrexagon.HingeExclusion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

variable {J : Camera} {K : Knot} {p t x z : ℝ} {g : ℝ → ℝ} {L : View.Form}

theorem separate_of_sides (l : Left (-g) t) (r : Right g t) (no : ¬ Oscillates g t)
    (eq : g = View.height K t L) : View.Separates K t L := by
  have nl : ¬ Left g t := fun h => no (left_osc h l)
  have nr : ¬ Right (-g) t := fun h => no (right_osc r h)
  unfold Left at nl
  unfold Right at nr
  push Not at nl nr
  obtain ⟨a,at',hl⟩ := nl
  obtain ⟨b,tb,hr⟩ := nr
  constructor
  · refine ⟨min (t-a) (b-t),lt_min (sub_pos.mpr at') (sub_pos.mpr tb),?_,?_⟩
    · rintro i ⟨h,k⟩
      rw [← eq]
      exact hl i ⟨by linarith only [h,min_le_left (t-a) (b-t)],k⟩
    rintro i ⟨h,k⟩
    rw [← eq]
    simpa using hr i ⟨h,by linarith only [k,min_le_right (t-a) (b-t)]⟩
  · rw [← eq]
    simpa using ((nhdsLT_basis t).frequently_iff (q := fun i => 0 < (-g) i)).mpr l
  · rw [← eq]
    exact (nhdsGT_basis t).frequently_iff.mpr r

theorem signal_eq (m : AtPlane J K p t x z) : signal J K p = View.height K t J.Y := by
  funext u
  change J.Y (ray K p u) = J.Y (ray K t u)
  rw [Horizontal.change_origin K p t,map_sub,show J.Y (ray K p t) = 0 from m.level,sub_zero]

theorem separate (m : AtPlane J K p t x z) (both : t ∈ bothSet (signal J K p))
    (no : ¬ Oscillates (signal J K p) t) :
    ∃ L : View.Form, View.Separates K t L := by
  rcases both_cases both with ⟨l,n⟩|⟨r,n⟩|⟨l,n⟩|⟨l,r⟩
  · exact (no (left_osc l n)).elim
  · exact (no (right_osc r n)).elim
  · have no' : ¬ Oscillates (-(signal J K p)) t :=
      fun h => no (by simpa using osc_neg h)
    exact ⟨-J.Y,separate_of_sides (by simpa only [neg_neg] using l) n no'
      (by rw [signal_eq m]; rfl)⟩
  exact ⟨J.Y,separate_of_sides l r no (signal_eq m)⟩

theorem Remote.no_osc {d h b e y : ℝ} (v : Remote J K p t d h b x e y z)
    (pin : b ∈ pins (signal J K p) t)
    (absent : ¬ Minor.HasCertificate K) : ¬ Oscillates (signal J K p) b := by
  rintro (l|r)
  · have a : Left (signal J K p) b := fun _ k => (l _ k).2
    have n : Left (-(signal J K p)) b := fun _ k => by simpa using (l _ k).1
    exact absent (v.left pin a n)
  have near := site_pos v.mid
  obtain ⟨a,c,⟨ab,bc⟩,sub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (inter_mem near (Iio_mem_nhds v.bp))
  obtain ⟨i,⟨bi,ic⟩,pos⟩ := (r c bc).2
  have n : Right (-(signal J K p)) b := fun _ k => by simpa using (r _ k).1
  exact absent (v.after pin (Or.inl (Or.inr r)) n bi (sub ⟨ab.trans bi,ic⟩).2
    (fun u hu => (sub ⟨ab.trans hu.1,hu.2.trans ic⟩).1) pos)

end
end Tame.Level

end
