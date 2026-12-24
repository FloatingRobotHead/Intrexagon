module

public import Intrexagon.FlatAccess

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

def Flat (g : ℝ → ℝ) (u : ℝ) := ∀ᶠ v in 𝓝 u, g v = 0

theorem flat_iff {g : ℝ → ℝ} {u : ℝ} : Flat g u ↔ ¬Plus g u ∧ ¬Minus g u := by
  simp only [Flat,Plus,Minus,not_frequently,not_lt]
  constructor
  · intro f
    exact ⟨f.mono (fun _ eq => eq.le),f.mono (fun _ eq => eq.ge)⟩
  rintro ⟨l,r⟩
  exact (l.and r).mono (fun _ h => h.1.antisymm h.2)

theorem Flat.neg {g : ℝ → ℝ} {u : ℝ} (h : Flat g u) : Flat (-g) u := by
  simpa [Flat] using h

theorem Flat.not_both {g : ℝ → ℝ} {u : ℝ} (h : Flat g u) (b : u ∈ bothSet g) :
    False := (flat_iff.mp h).1 b.2.1

structure Guard (J : Camera) (K : Knot) (p b d x z w : ℝ) : Prop where
  rule : Rules J K p
  absent : ¬ Minor.HasCertificate K
  bd : b < d
  dp : d < p
  first : AtPlane J K p b x z
  last : AtPlane J K p d x w
  ht : w < z
  full : Full (signal J K p) d b
  both : Brackets (signal J K p) (Ioo b d)

variable {J : Camera} {K : Knot} {p a b h d x X e z y w : ℝ}

theorem Guard.flat (v : Guard J K p b d x z w) (ab : a < b) (bh : b < h) (hd : h < d)
    (pa : p < a+1) (ma : AtPlane J K p a X e) (mh : AtPlane J K p h X y) (ey : e < y) :
    Flat (signal J K p) a ∧ Flat (signal J K p) h := by
  have lk : Linked J K a b h d p := ⟨⟨ab,bh,hd,v.dp,pa⟩,X,x,e,z,y,w,
    ma,v.first,mh,v.last,ey,v.ht⟩
  obtain ⟨⟨u,⟨bu,ud⟩,nu⟩,⟨i,⟨bi,id⟩,pi⟩⟩ := v.both
  have no : ¬ Far (signal J K p) a h := fun f =>
    v.absent (v.rule _ _ _ _ lk (Or.inl (Support.after mh.level f v.full bi id pi)))
  have yes : ¬ Far (-(signal J K p)) a h := fun f =>
    v.absent (v.rule _ _ _ _ lk (Or.inr (Support.after (by simp [mh.level])
      f v.full.neg bu ud (by simpa using nu))))
  simp only [Far,not_or,plus_neg,minus_neg] at no yes
  exact ⟨flat_iff.mpr ⟨no.1,yes.1⟩,flat_iff.mpr ⟨yes.2,no.2⟩⟩

theorem Guard.incoming (v : Guard J K p b d x z w) (bh : b < h) (hd : h < d)
    (pb : p < b+1) (mh : AtPlane J K p h x y) (zy : z < y)
    (flat : Flat (signal J K p) h) (free : Free J K p h x y) :
    ∀ᶠ u in 𝓝 b, u < b → signal J K p u = 0 → Flat (signal J K p) u := by
  obtain ⟨a,za,ay⟩ := exists_between zy
  have cover := free.cover mh flat (Ioo_mem_nhds bh hd) (Ioi_mem_nhds ay)
  have near := lim_planeSites v.first
  have proj := ((continuous_fst.tendsto (x,z)).comp near).eventually cover
  have below := ((continuous_snd.tendsto (x,z)).comp near).eventually (gt_mem_nhds za)
  filter_upwards [site_pos v.first,proj,below,Ioi_mem_nhds (show p-1 < b by linarith)]
    with u pos hit low pu ub zero
  obtain ⟨i,⟨bi,id⟩,alt,hi,on⟩ := hit
  exact (v.flat ub bi id (sub_lt_iff_lt_add.mp pu) (site zero pos) on
    (lt_trans low (show a < alt from hi))).1

theorem Guard.outgoing (v : Guard J K p b d x z w) (ab : a < b)
    (pa : p < a+1) (ma : AtPlane J K p a x e) (ez : e < z)
    (flat : Flat (signal J K p) a) (free : Free J K p a x e) :
    ∀ᶠ u in 𝓝 b, b < u → signal J K p u = 0 → Flat (signal J K p) u := by
  obtain ⟨r,er,rz⟩ := exists_between ez
  have cover := free.cover ma flat (Ioo_mem_nhds (show p-1 < a by linarith) ab) (Iio_mem_nhds er)
  have near := lim_planeSites v.first
  have proj := ((continuous_fst.tendsto (x,z)).comp near).eventually cover
  have above := ((continuous_snd.tendsto (x,z)).comp near).eventually (lt_mem_nhds rz)
  filter_upwards [site_pos v.first,proj,above,Iio_mem_nhds v.bd]
    with u pos hit high ud bu zero
  obtain ⟨i,⟨pi,ib⟩,alt,hi,on⟩ := hit
  exact (v.flat ib bu ud (by linarith) on (site zero pos)
    (lt_trans (show alt < r from hi) high)).2

variable {g : ℝ → ℝ} {t : ℝ}

theorem Left.only (l : Left g b) (cg : Continuous g) (z : g b = 0)
    (hf : ∀ᶠ u in 𝓝 b, u < b → g u = 0 → Flat g u) :
    b ∈ pins g t ∧ ¬Left (-g) b := by
  obtain ⟨a,d,⟨ab,bd⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hf
  have pos (u) (m : u ∈ Ioo a b) : 0 < g u := by
    by_contra! no
    obtain ⟨i,⟨ui,ib⟩,pi⟩ := l u m.2
    obtain ⟨q,⟨uq,qi⟩,qz,_,plus⟩ := left_endpoint (t := t) cg ui no pi
    have qb := qi.trans ib
    have ff := sub (show q ∈ Ioo a d from ⟨m.1.trans_le uq,qb.trans bd⟩)
    exact (flat_iff.mp (ff qb qz)).1 plus
  refine ⟨pin_left z ab (fun u h => (pos u h).ne'),?_⟩
  intro n
  obtain ⟨i,m,neg⟩ := n _ ab
  exact (pos i m).asymm (by simpa using neg)

theorem Right.only (r : Right g b) (cg : Continuous g) (z : g b = 0)
    (hf : ∀ᶠ u in 𝓝 b, b < u → g u = 0 → Flat g u) :
    b ∈ pins g t ∧ ¬Right (-g) b := by
  obtain ⟨a,d,⟨ab,bd⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hf
  have pos (u) (m : u ∈ Ioo b d) : 0 < g u := by
    by_contra! no
    obtain ⟨i,⟨bi,iu⟩,pi⟩ := r u m.1
    obtain ⟨q,⟨iq,qu⟩,qz,_,plus⟩ := right_endpoint (t := t) cg iu pi no
    have bq := bi.trans iq
    have ff := sub (show q ∈ Ioo a d from ⟨ab.trans bq,qu.trans_lt m.2⟩)
    exact (flat_iff.mp (ff bq qz)).1 plus
  refine ⟨pin_right z bd (fun u h => (pos u h).ne'),?_⟩
  intro n
  obtain ⟨i,m,neg⟩ := n _ bd
  exact (pos i m).asymm (by simpa using neg)

end
end Tame.Level

end
