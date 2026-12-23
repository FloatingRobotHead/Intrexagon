module

public import Intrexagon.Consequences.CoreThree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace IndependentIntrexagon
open Set Direct Hull Filter Topology
noncomputable section

/-- Local maxima on the periodic lift, counted once per point of the knot.
Use non-strict maxima, and allow infinitely many. -/
def peakSet (K : Knot) (H : Form) : Set Space :=
  K.curve '' {x | IsLocalMax (H ∘ K.curve) x}

def peaks (K : Knot) (H : Form) : ENat := (peakSet K H).encard

def peakComponents (K : Knot) (H : Form) : ENat :=
  (connectedComponentIn (peakSet K H) '' peakSet K H).encard

/-- All nonzero linear heights are allowed. Rescaling by a positive scalar
preserves the local maxima. We allow even continuous representatives. -/
def superbridgeIndex (K : Knot) : ENat :=
  ⨅ (J : Knot) (_ : AmbientIsotopic (range K.curve) (range J.curve)),
    ⨆ (H : Form) (_ : H ≠ 0), peakComponents J H

private lemma count_samples {n : ℕ} {K : Knot} {S : Set Space} (x : Fin n → ℝ)
    (mem : ∀ i, K.curve (x i) ∈ S)
    (ord : ∀ i j, i < j → x i < x j ∧ x j < x i + 1) : (n : ENat) ≤ S.encard := by
  have diff (i j) (lt : i < j) : K.curve (x i) ≠ K.curve (x j) := by
    obtain ⟨a,b⟩ := ord i j lt
    have per (t : ℝ) (z : ℤ) : K.curve (t-z) = K.curve t := by
      simpa using K.periodic.sub_int_mul_eq (x:=t) z
    have l := Int.floor_le (x i)
    have u := Int.lt_floor_add_one (x i)
    intro eq
    rcases lt_or_ge (x j - ⌊x i⌋) 1 with h|h
    · have e := K.embedded (x₁:=x i-⌊x i⌋) (x₂:=x j-⌊x i⌋)
        ⟨by linarith,by linarith⟩ ⟨by linarith,h⟩ (by rw [per,per,eq])
      linarith
    have e := K.embedded (x₁:=x i-⌊x i⌋) (x₂:=x j-⌊x i⌋-1)
      ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by rw [K.periodic.sub_eq,per,per,eq])
    linarith
  have inj : Function.Injective (K.curve ∘ x) := by
    intro i j eq
    exact le_antisymm (le_of_not_gt fun h => diff j i h eq.symm) (le_of_not_gt fun h => diff i j h eq)
  simpa [encard_univ,ENat.card_eq_coe_fintype_card] using
    encard_le_encard_of_injOn (show MapsTo (K.curve ∘ x) univ S from fun i _ => mem i) inj.injOn

private lemma peak {f : ℝ → ℝ} (cf : Continuous f) {a b c : ℝ}
    (ab : a < b) (bc : b < c) (l : f a < f b) (r : f c < f b) :
    ∃ x ∈ Ioo a c, IsLocalMax f x := by
  obtain ⟨x,⟨hx,hy⟩,m⟩ := isCompact_Icc.exists_isMaxOn
    ⟨b,⟨ab.le,bc.le⟩⟩ cf.continuousOn
  have e : f b ≤ f x := m (show b ∈ Icc a c from ⟨ab.le,bc.le⟩)
  have u := hx.lt_of_ne (fun h => (l.trans_le e).ne (congrArg f h))
  have v := hy.lt_of_ne (fun h => (r.trans_le e).ne (congrArg f h.symm))
  exact ⟨x,⟨u,v⟩,m.isLocalMax (Icc_mem_nhds u v)⟩

/-- Moving the level between the higher low and the lower high removes
glancing contacts. Start at a low mark in either sign convention. -/
private lemma strict_four {K : Knot} {H : Form} {s : ℝ} (w : FourCuts K H s) :
    ∃ a b c d r : ℝ, a < b ∧ b < c ∧ c < d ∧ d < a+1 ∧
      H (K.curve a) < r ∧ r < H (K.curve b) ∧ H (K.curve c) < r ∧ r < H (K.curve d) := by
  obtain ⟨a,b,c,d,ab,bc,cd,da,w⟩ := w
  have aux {x y z u : ℝ} (h : max x z < min y u) :
      ∃ r, x < r ∧ r < y ∧ z < r ∧ r < u := by
    obtain ⟨r,l,h⟩ := exists_between h
    exact ⟨r,(max_lt_iff.mp l).1,(lt_min_iff.mp h).1,(max_lt_iff.mp l).2,(lt_min_iff.mp h).2⟩
  have sep : max (H (K.curve a)) (H (K.curve c)) < min (H (K.curve b)) (H (K.curve d)) ∨
      max (H (K.curve b)) (H (K.curve d)) < min (H (K.curve c)) (H (K.curve a)) := by
    simp only [max_lt_iff,lt_min_iff]
    rcases w with h|h|h|h
    all_goals obtain ⟨p,q,r,t⟩ := h
    all_goals first | left; constructor <;> constructor <;> linarith
                    | right; constructor <;> constructor <;> linarith
  rcases sep with h|h <;> obtain ⟨m,g⟩ := aux h
  · exact ⟨a,b,c,d,m,ab,bc,cd,da,g⟩
  exact ⟨b,c,d,a+1,m,bc,cd,da,by linarith,by rwa [K.periodic]⟩

-- The first descent to the level cannot be a local maximum, even on a flat arc.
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

private lemma three_peaks {K : Knot} {H : Form} {s : ℝ} {t : Fin 6 → ℝ}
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

variable (A : IntrexagonTheorem) (K : Knot) (kn : ¬ IsUnknot (range K.curve))
include A kn

theorem second_hull_segment :
    ∃ P Q : Space, P ≠ Q ∧ segment ℝ P Q ⊆ secondHull K := by
  obtain ⟨t,o,m,⟨P,Q,ne,w⟩,_⟩ := shared_geometry (A K kn)
  refine ⟨P,Q,ne,?_⟩
  rintro _ ⟨a,b,ha,hb,sum,rfl⟩ H nz
  apply transfer o (by linarith [(m 0).1,(m 5).2])
  apply w H _ nz
  simp only [map_add,map_smul,smul_eq_mul]
  rw [show a = 1-b by linarith]
  nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ 1-b by linarith) hb) (sq_nonneg (H P-H Q))]

theorem crookedness (H : Form) (ne : H ≠ 0) : 2 ≤ peaks K H := by
  obtain ⟨P,h⟩ := second_hull A K kn
  obtain ⟨a,b,c,d,s,ab,bc,cd,da,l,m,n,p⟩ := strict_four (h H ne)
  have ct := H.continuous_of_finiteDimensional.comp K.continuous
  obtain ⟨x,⟨xa,xc⟩,px⟩ := peak ct ab bc (l.trans m) (n.trans m)
  obtain ⟨y,⟨yc,ya⟩,py⟩ := peak ct cd da (n.trans p)
    (by simp only [Function.comp_apply,K.periodic a]; exact l.trans p)
  apply count_samples (K:=K) ![x,y]
  · intro i; refine ⟨_,?_,rfl⟩; fin_cases i <;> first | exact px | exact py
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij
  norm_num
  constructor <;> linarith

theorem four_sections (H : Form) (ne : H ≠ 0) :
    ∃ s : ℝ, 4 ≤ (range K.curve ∩ {p | H p = s}).encard := by
  obtain ⟨P,h⟩ := second_hull A K kn
  obtain ⟨a,b,c,d,s,ab,bc,cd,da,l,m,n,p⟩ := strict_four (h H ne)
  have ct := H.continuous_of_finiteDimensional.comp K.continuous
  obtain ⟨x,⟨xa,xb⟩,ex⟩ := intermediate_value_Ioo ab.le ct.continuousOn (show s ∈ _ from ⟨l,m⟩)
  obtain ⟨y,⟨yb,yc⟩,ey⟩ := intermediate_value_Ioo' bc.le ct.continuousOn (show s ∈ _ from ⟨n,m⟩)
  obtain ⟨z,⟨zc,zd⟩,ez⟩ := intermediate_value_Ioo cd.le ct.continuousOn (show s ∈ _ from ⟨n,p⟩)
  have last : (H ∘ K.curve) (a+1) < s := by simpa only [Function.comp_apply,K.periodic a] using l
  obtain ⟨u,⟨ud,ua⟩,eu⟩ := intermediate_value_Ioo' da.le ct.continuousOn (show s ∈ _ from ⟨last,p⟩)
  refine ⟨s,count_samples (K:=K) ![x,y,z,u] ?_ ?_⟩
  · intro i; refine ⟨mem_range_self _,?_⟩
    fin_cases i <;> first | exact ex | exact ey | exact ez | exact eu
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num <;> constructor <;> linarith

/-- An open set of pairs (linear functional, level). Both may vary. -/
theorem open_six :
    ∃ U : Set ((Space →L[ℝ] ℝ) × ℝ), IsOpen U ∧ U.Nonempty ∧
      ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      TrefoilHexagon (K.curve ∘ t) ∧ ∀ p ∈ U,
        Zigzag (K.curve ∘ t) p.1.toLinearMap p.2 ∧ SixAt K p.1.toLinearMap p.2 ∧
        3 ≤ peakComponents K p.1.toLinearMap := by
  obtain ⟨t,o,m,tr⟩ := A K kn
  obtain ⟨_,⟨H,s,alt⟩,_⟩ := arbitrary_hexagon tr
  let U : Set ((Space →L[ℝ] ℝ) × ℝ) := {p | Zigzag (K.curve ∘ t) p.1.toLinearMap p.2}
  refine ⟨U,?_,⟨(LinearMap.toContinuousLinearMap H,s),alt⟩,t,o,m,tr,fun p hp =>
    ⟨hp,six_at K t o m hp,three_peaks o m hp⟩⟩
  have ev (i : Fin 6) : Continuous (fun p : (Space →L[ℝ] ℝ) × ℝ => p.1 ((K.curve ∘ t) i)) :=
    continuous_fst.clm_apply continuous_const
  unfold U Zigzag
  simp only [Set.ofPred_and]
  exact (isOpen_lt continuous_snd (ev 0)).inter ((isOpen_lt (ev 1) continuous_snd).inter
    ((isOpen_lt continuous_snd (ev 2)).inter ((isOpen_lt (ev 3) continuous_snd).inter
    ((isOpen_lt continuous_snd (ev 4)).inter (isOpen_lt (ev 5) continuous_snd)))))

theorem superbridge_lower : 3 ≤ superbridgeIndex K := by
  apply le_iInf; intro J
  apply le_iInf; intro iso
  have nj : ¬ IsUnknot (range J.curve) := fun h => kn (iso.trans h)
  obtain ⟨_,_,⟨p,hp⟩,_,_,_,_,go⟩ := open_six A J nj
  obtain ⟨_,⟨ne,_⟩,h⟩ := go p hp
  exact le_iSup_of_le p.1.toLinearMap (le_iSup_of_le ne h)

end
end IndependentIntrexagon

end
