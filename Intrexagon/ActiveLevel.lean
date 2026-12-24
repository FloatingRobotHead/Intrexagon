module

public import Intrexagon.CutAlternatives

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

def NonflatGap (g : ℝ → ℝ) (i j : ℝ) := ∃ u ∈ Ioo i j, g u ≠ 0

def Active (g : ℝ → ℝ) (i j : ℝ) :=
  (Initial g i j ∧ Far g j i) ∨ (Initial (-g) i j ∧ Far (-g) j i)

def Backward (J : Camera) (K : Knot) (p i j : ℝ) :=
  ∃ x z y, AtPlane J K p i x z ∧ AtPlane J K p j x y ∧ y < z ∧ Active (signal J K p) i j

def Across (t : ℝ) (R : ℝ → ℝ → Prop) :=
  ∀ a < t, ∀ b > t, ∃ i ∈ Ioo a t, ∃ j ∈ Ioo t b, R i j

variable {J : Camera} {K : Knot} {p t z i j k l : ℝ} {g : ℝ → ℝ} {R S : ℝ → ℝ → Prop}

theorem initial_choice (h : NonflatGap g i j) : Initial g i j ∨ Initial (-g) i j := by
  by_cases a : Initial g i j
  · exact Or.inl a
  right
  have gap : NonflatGap (-g) i j := by simpa [NonflatGap] using h
  have ex : ∃ u ∈ Ioc i j, NonflatGap g i u ∧ ∀ v ∈ Ioo i u, g v ≤ 0 := by
    by_contra! no
    exact a ⟨h,fun u m r => no u m r⟩
  obtain ⟨u,⟨iu,_⟩,⟨v,⟨iv,vu⟩,gv⟩,le⟩ := ex
  refine ⟨gap,?_⟩
  rintro w _ ⟨q,⟨iq,qw⟩,nz⟩
  rcases le_total u w with few|many
  · exact ⟨v,⟨iv,vu.trans_le few⟩,by simpa using (le v ⟨iv,vu⟩).lt_of_ne gv⟩
  have n : g q ≠ 0 := by simpa using nz
  exact ⟨q,⟨iq,qw⟩,by simpa using (le q ⟨iq,qw.trans_le many⟩).lt_of_ne n⟩

theorem active_of_full (f : Full g j i) (h : NonflatGap g i j) : Active g i j :=
  (initial_choice h).imp (fun a => ⟨a,f.1⟩) (fun a => ⟨a,f.2⟩)

theorem Chosen.guard (a : Chosen J K p t) (z : Linked J K i j k l p)
    (act : Active (signal J K p) j l) (f : Full (signal J K p) i k) :
    Minor.HasCertificate K := by
  rcases act with ⟨r,h⟩|⟨r,h⟩
  · exact a.rules.guard z r h f.1
  exact a.flip.rules.guard z.opposite (by rwa [opposite_signal]) (by rwa [opposite_signal])
    (by rw [opposite_signal]; exact f.2)

theorem Across.split (a : Across t (fun i j => R i j ∨ S i j)) :
    Across t R ∨ Across t S := by
  by_contra! no
  unfold Across at no
  push Not at no
  obtain ⟨⟨u,ut,v,tv,p⟩,⟨w,wt,r,tr,q⟩⟩ := no
  obtain ⟨i,⟨ii,it⟩,j,⟨tj,jj⟩,s⟩ := a _ (max_lt ut wt) _ (lt_min tv tr)
  exact s.elim (p i ⟨(le_max_left _ _).trans_lt ii,it⟩ j ⟨tj,jj.trans_le (min_le_left _ _)⟩)
    (q i ⟨(le_max_right _ _).trans_lt ii,it⟩ j ⟨tj,jj.trans_le (min_le_right _ _)⟩)

theorem Chosen.no_backward (a : Chosen J K p t) (absent : ¬ Minor.HasCertificate K)
    (low : LowerFrom J K p t (𝓝[<] t)) : ¬ Across t (Backward J K p) := by
  intro hit
  obtain ⟨i,⟨pi,it⟩,⟨e,ez,on⟩,f⟩ := frequently_iff.mp low
    (Ioo_mem_nhdsLT (show p-1 < t by linarith only [a.pt]))
  obtain ⟨j,⟨ij,jt⟩,l,⟨tl,lp⟩,w,v,u,m,n,k,act⟩ := hit i it p a.tp
  exact absent (a.guard ⟨⟨ij,jt,tl,lp,sub_lt_iff_lt_add.mp pi⟩,_,w,e,v,_,u,
    on,m,a.mark,n,ez,k⟩ act f)

end
end Tame.Level

end
