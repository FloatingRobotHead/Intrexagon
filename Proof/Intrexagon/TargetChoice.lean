module

public import Intrexagon.FiberControl

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def Shares (g : ℝ → ℝ) (t u : ℝ) :=
  (Plus g u → Plus g t) ∧ (Minus g u → Minus g t)

def Above (J : Camera) (K : Knot) (p t i : ℝ) :=
  Higher J K p (planeSites J K p t).1 (planeSites J K p t).2 i

variable {J : Camera} {K : Knot} {p L t R i : ℝ} {g : ℝ → ℝ}

theorem shares_near (g : ℝ → ℝ) (t : ℝ) : ∀ᶠ u in 𝓝 t, Shares g t u := by
  have sign (P : ℝ → Prop) :
      ∀ᶠ u in 𝓝 t, (∃ᶠ x in 𝓝 u, P x) → (∃ᶠ x in 𝓝 t, P x) := by
    by_cases h : ∃ᶠ x in 𝓝 t, P x
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [(not_frequently.mp h).eventually_nhds] with u e f
    exact (f e).elim
  exact (sign (fun x => 0 < g x)).and (sign (fun x => g x < 0))

theorem Shares.full (h : Shares g t i) (nf : ¬ Flat g i) : Full g i t := by
  rw [flat_iff,not_and_or,not_not,not_not] at nf
  rcases nf with s|s
  · exact full_of_plus s (h.1 s)
  simpa only [neg_neg] using
    (full_of_plus ((plus_neg g i).mpr s) ((plus_neg g t).mpr (h.2 s))).neg

theorem Chosen.target (v : Chosen J K p t) {P Q : ℝ → Prop}
    (a : ∀ᶠ i in 𝓝[<] t, P i) (b : ∀ᶠ i in 𝓝[>] t, Q i) :
    ∃ L R, Target J K p L t R ∧ (∀ i ∈ Icc L R, Shares (signal J K p) t i) ∧
      (∀ i ∈ Ico L t, P i) ∧ (∀ i ∈ Ioc t R, Q i) := by
  obtain ⟨l,lt,left⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp a
  obtain ⟨r,tr,right⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp b
  have pt : p-1 < t := by linarith only [v.pt]
  obtain ⟨u,w,⟨ut,tw⟩,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (((site_pos v.mark).and (shares_near (signal J K p) t)).and
      (show ∀ᶠ x in 𝓝 t, x ∈ Ioo (p-1) p from Ioo_mem_nhds pt v.tp))
  obtain ⟨L,mL,Lt⟩ := exists_between (max_lt ut (show l < t from lt))
  obtain ⟨R,tR,Rm⟩ := exists_between (lt_min tw (show t < r from tr))
  have sub := Icc_subset_Ioo (max_lt_iff.mp mL).1 (lt_min_iff.mp Rm).1
  refine ⟨L,R,⟨Lt,tR,?_,?_,fun i e => (inc (sub e)).1.1⟩,fun i e => (inc (sub e)).1.2,
    fun i e => left ⟨(max_lt_iff.mp mL).2.trans_le e.1,e.2⟩,
    fun i e => right ⟨e.1,e.2.trans_lt (lt_min_iff.mp Rm).2⟩⟩
  · exact (inc (sub (right_mem_Icc.mpr (Lt.trans tR).le))).2.2
  have le : p-1 < L := (inc (sub (left_mem_Icc.mpr (Lt.trans tR).le))).2.1
  linarith only [le]

theorem Chosen.clear (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (l : ¬ LowerFrom J K p t (𝓝[<] t)) (r : ¬ LowerFrom J K p t (𝓝[>] t))
    {P Q : ℝ → Prop} (a : ∀ᶠ i in 𝓝[<] t, P i) (b : ∀ᶠ i in 𝓝[>] t, Q i) :
    ∃ L R, ClearArc J K p L t R ∧ (∀ i ∈ Icc L R, Shares (signal J K p) t i) ∧
      (∀ i ∈ Ico L t, P i) ∧ (∀ i ∈ Ioc t R, Q i) := by
  obtain ⟨L,R,h,sh,A,B⟩ := v.target ((not_frequently.mp l).and a) ((not_frequently.mp r).and b)
  obtain ⟨u,lu,ut⟩ := exists_rat_btwn h.lt
  obtain ⟨w,tw,wr⟩ := exists_rat_btwn h.tr
  have sub := Icc_subset_Icc lu.le wr.le
  have g : Target J K p u t w := ⟨ut,tw,wr.trans h.rp,h.pl.trans (by gcongr),
    fun i m => h.live i (sub m)⟩
  have x (i) (hi : i ∈ Ico (u:ℝ) t) := A i ⟨lu.le.trans hi.1,hi.2⟩
  have y (i) (hi : i ∈ Ioc t (w:ℝ)) := B i ⟨hi.1,hi.2.trans wr.le⟩
  exact ⟨u,w,⟨g,v,fail,⟨u,w,rfl,rfl⟩,fun i hi => (x i hi).1,fun i hi => (y i hi).1⟩,
    fun i m => sh i (sub m),fun i hi => (x i hi).2,fun i hi => (y i hi).2⟩

theorem alt_ne_of_lt {j : ℝ} (f : Faithful J) (fi : front J K p i) (fj : front J K p j)
    (ij : i < j) (ji : j < i+1) (e : proj J K p i = proj J K p j) :
    alt J K p i ≠ alt J K p j := by
  have x := marks_differ f ij ji fi fj e
  intro q
  simp only [alt,Placed.ray,map_sub,inv_inj,sub_left_inj] at q
  exact x q

theorem Target.diff_alt {j : ℝ} (r : Target J K p L t R) (v : Faithful J)
    (li : L ≤ i) (ij : i < j) (jr : j ≤ R) (e : proj J K p i = proj J K p j) :
    alt J K p i ≠ alt J K p j :=
  alt_ne_of_lt v (r.live _ ⟨li,ij.le.trans jr⟩) (r.live _ ⟨li.trans ij.le,jr⟩)
    ij (r.small li jr) e

theorem Chosen.mate (v : Chosen J K p t) (hi : Chord.front J K p i)
    (same : proj J K p i = proj J K p t) :
    AtPlane J K p i (planeSites J K p t).1 (alt J K p i) := by
  have e : (proj J K p i).2 = 0 := by rw [same,on_proj v.mark]
  have z := hi.mark e
  rwa [layer_zero,same,on_proj v.mark] at z

end
end Tame.Level

end
