module

public import Peaks
public import Planes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Direct Filter Topology
noncomputable section

def peakComponents (K : Knot) (H : Form) : ENat :=
  (connectedComponentIn (peakSet K H) '' peakSet K H).encard

private lemma cut {K : Knot} {H : Form} {a b s : ℝ} (la : 0 ≤ a) (ab : a < b)
    (hb : b < 1) (l : s < H (K.curve a)) (r : H (K.curve b) < s) :
    ∃ q ∈ Ioc a b, H (K.curve q) ≤ s ∧ K.curve q ∉ peakSet K H := by
  let f := H ∘ K.curve
  have cf : Continuous f := H.continuous_of_finiteDimensional.comp K.continuous
  have compact : IsCompact (Icc a b ∩ {t | f t ≤ s}) :=
    isCompact_Icc.inter_right (isClosed_le cf continuous_const)
  obtain ⟨q,⟨⟨aq,qb⟩,lo⟩,mn⟩ := compact.exists_isMinOn
    ⟨b,⟨ab.le,le_rfl⟩,r.le⟩ continuousOn_id
  have lt : a < q := aq.lt_of_ne (by rintro rfl; exact (not_le.mpr l) lo)
  refine ⟨q,⟨lt,qb⟩,lo,?_⟩
  rintro ⟨x,hx,e⟩
  have per (t : ℝ) : K.curve (t-⌊x⌋) = K.curve t := by
    simpa using K.periodic.sub_int_mul_eq (x:=t) ⌊x⌋
  have eq : x-⌊x⌋ = q := K.embedded
    ⟨by linarith [Int.floor_le x],by linarith [Int.lt_floor_add_one x]⟩
    ⟨la.trans aq,qb.trans_lt hb⟩ ((per x).trans e)
  change ∀ᶠ y in 𝓝 x, f y ≤ f x at hx
  have hy : ∀ᶠ y in 𝓝[<] x, f y ≤ f x ∧ a+⌊x⌋ < y :=
    (hx.and (show ∀ᶠ y in 𝓝 x, a+⌊x⌋ < y from Ioi_mem_nhds (by linarith))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨y,⟨h1,h2⟩,h3⟩ := (hy.and (show ∀ᶠ y in 𝓝[<] x, y < x from self_mem_nhdsWithin)).exists
  have val : f (y-⌊x⌋) ≤ s := by
    change H (K.curve _) ≤ s
    rw [per]
    exact h1.trans (by change H (K.curve x) ≤ s; rw [e]; exact lo)
  have bad : q ≤ y-⌊x⌋ := mn (show y-⌊x⌋ ∈ Icc a b ∩ {t | f t ≤ s} from
    ⟨⟨by linarith,by linarith⟩,val⟩)
  linarith

lemma three_peaks {K : Knot} {H : Form} {s : ℝ} {t : Fin 6 → ℝ}
    (ord : StrictMono t) (m : ∀ i, t i ∈ Ico 0 1) (z : Zigzag (K.curve ∘ t) H s) :
    3 ≤ peakComponents K H := by
  obtain ⟨a,b,c,d,e,f⟩ := z
  simp only [Function.comp_apply] at a b c d e f
  have ct := H.continuous_of_finiteDimensional.comp K.continuous
  have wrap : t 5 < t 0+1 := by linarith [(m 5).2,(m 0).1]
  obtain ⟨i,⟨ia,ib⟩,si,ni⟩ := cut (m 0).1 (ord (by decide)) (m 1).2 a b
  obtain ⟨j,⟨ja,jb⟩,sj,nj⟩ := cut (m 2).1 (ord (by decide)) (m 3).2 c d
  obtain ⟨k,⟨ka,kb⟩,sk,nk⟩ := cut (m 4).1 (ord (by decide)) (m 5).2 e f
  have i2 := ib.trans_lt (ord (show 1 < 2 by decide))
  have j4 := jb.trans_lt (ord (show 3 < 4 by decide))
  obtain ⟨x,⟨x1,x2⟩,px⟩ := peak ct i2 ja (si.trans_lt c) (sj.trans_lt c)
  obtain ⟨y,⟨y1,y2⟩,py⟩ := peak ct j4 ka (sj.trans_lt e) (sk.trans_lt e)
  obtain ⟨u,⟨u1,u2⟩,pu⟩ := peak ct (kb.trans_lt wrap) (add_lt_add_left ia 1)
    (by simp only [Function.comp_apply,K.periodic (t 0)]; exact sk.trans_lt a)
    (by simp only [Function.comp_apply,K.periodic (t 0),K.periodic i]; exact si.trans_lt a)
  let S := peakSet K H
  have sub : S ⊆ range K.curve := image_subset_range _ _
  have X : K.curve x ∈ S := ⟨x,px,rfl⟩
  have Y : K.curve y ∈ S := ⟨y,py,rfl⟩
  have U : K.curve u ∈ S := ⟨u,pu,rfl⟩
  have li := (m 0).1.trans ia.le
  have hk := kb.trans_lt (m 5).2
  have last (a b : ℝ) (ha : i ≤ a) (hb : b ≤ k) :
      K.curve u ∈ K.curve '' (Icc 0 a ∪ Icc b 1) := by
    rcases le_total u 1 with h|h
    · exact ⟨u,Or.inr ⟨hb.trans u1.le,h⟩,rfl⟩
    exact ⟨u-1,Or.inl ⟨by linarith,by linarith⟩,K.periodic.sub_eq u⟩
  have ij := (i2.trans ja).le
  have jk := (j4.trans ka).le
  have sx {v : Space} := separate_arcs (y:=v) K S sub li (jk.trans_lt hk) ni nj X
  have xx : K.curve x ∈ K.curve '' Icc i j := ⟨x,⟨x1.le,x2.le⟩,rfl⟩
  have xy := sx Y xx ⟨y,Or.inr ⟨y1.le,(y2.trans hk).le⟩,rfl⟩
  have xu := sx U xx (last i j le_rfl jk)
  have yu := separate_arcs K S sub (li.trans ij) hk nj nk Y U
    ⟨y,⟨y1.le,y2.le⟩,rfl⟩ (last j k ij le_rfl)
  let C := connectedComponentIn S
  have inc : {C (K.curve x), C (K.curve y), C (K.curve u)} ⊆ C '' S := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_image_of_mem C X,mem_image_of_mem C Y,mem_image_of_mem C U⟩
  refine le_trans ?_ (encard_le_encard inc)
  rw [encard_insert_of_notMem (by simp [C,xy,xu]),encard_insert_of_notMem (by simp [C,yu]),
    encard_singleton]
  norm_num

end
end Tame

end
