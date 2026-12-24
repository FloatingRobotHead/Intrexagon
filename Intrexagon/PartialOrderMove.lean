module

public import Intrexagon.AdversePairs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Filter Topology Turn PL Stack
noncomputable section

def reversedTests (f : ℝ → Strip) (P Q : Set ℝ) : Set Times :=
  Prod.swap ⁻¹' tests f P Q

structure Partial (M : Strip ≃ₜ Strip) (f : ℝ → Strip) (I P Q S : Set ℝ)
    (F : Set Strip) (δ : ℝ) (low : Bool := false) : Prop where
  appr : Made M
  short : Small M δ
  fixed : EqOn M id F
  lock : EqOn (M ∘ f) f (closure (if low then P else Q))
  horiz : ∀ i ∈ I, (M (f i)).2.1 = (f i).2.1
  moved : ∀ i ∈ S, M (f i) ≠ f i
  remains : ∀ i ∈ P, ∀ j ∈ Q, (M (f j)).1 < (M (f i)).1 →
    (M (f i)).2 = (M (f j)).2 →
      if low then M (f j) = f j ∧ j ∉ S else M (f i) = f i ∧ i ∉ S
  thin : ∀ L R, Icc L R ⊆ I → (∀ u, Thin f (Icc L R) u) →
    ∀ u, Thin (M ∘ f) (Icc L R) u

variable {k f : ℝ → Strip} {I P Q S : Set ℝ} {F : Set Strip} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {L R : ℝ}

theorem thin_on {v : Z} (e : ∀ i ∈ Icc L R, (k i).2 = (f i).2)
    (a : Thin k (Icc L R) v) : Thin f (Icc L R) v := by
  intro i mi j mj lt x y
  obtain ⟨w,m,n⟩ := a _ mi _ mj lt ((e i mi).trans x) ((e j mj).trans y)
  exact ⟨w,m,fun s => n ((e _ (Icc_subset_Icc mi.1 mj.2 (Ioo_subset_Icc_self m))).trans s)⟩

def KeepsOrder (k g : ℝ → Strip) (P Q : Set ℝ) :=
  ∀ i j, (i,j) ∈ tests k P Q →
    ((k i).2.2 < (k j).2.2 → (g i).2.2 < (g j).2.2) ∧
    ((k j).2.2 < (k i).2.2 → (g j).2.2 < (g i).2.2)

theorem Pieces.reversed (h : Pieces f I P Q) : Review f I (reversedTests f P Q) :=
  ⟨h.comp,h.cont,h.inj,fun _ m => ⟨h.last m.2.1,h.first m.1⟩,fun _ m => m.2.2.2.symm⟩

theorem Pieces.strong_motion (h : Pieces k I P Q) (low : Bool)
    (s : LowerBy k f I) (cf : IsClosed F) (p : 0 < δ)
    (sub : S ⊆ I) (out : ∀ i ∈ S, i ∉ closure (if low then P else Q) ∧ f i ∉ F)
    (group : groupSigns k (if low then reversedTests k P Q else tests k P Q) S) :
    ∃ M, Partial M f I P Q S F δ low ∧ KeepsOrder k (M ∘ f) P Q := by
  obtain ⟨G,g,e,b,a⟩ := s.chart
  let B := if low then P else Q
  let E := if low then reversedTests k P Q else tests k P Q
  have rev : Review k I E := by
    cases low
    · exact h.review
    exact h.reversed
  let U := (G ⁻¹' F) ∪ k '' closure B
  have inc : B ⊆ I := by
    unfold B
    split
    · exact h.first
    exact h.last
  have inside : closure B ⊆ I := closure_minimal inc h.comp.isClosed
  have c : IsClosed U := (cf.preimage G.continuous).union
    (((h.comp.of_isClosed_subset isClosed_closure inside).image_of_continuousOn
      (h.cont.mono inside)).isClosed)
  have q (j) (mj : j ∈ closure B) : k j ∈ U := Or.inr (mem_image_of_mem k mj)
  have away (i) (mi : i ∈ S) : k i ∉ U := by
    rintro (m|⟨j,n,eq⟩)
    · have v : G (k i) = f i := e (sub mi)
      exact (out i mi).2 (v ▸ (show G (k i) ∈ F from m))
    exact (out i mi).1 ((h.inj (inside n) (sub mi) eq) ▸ n)
  have op (C : Set Event) : IsOpen {x : Strip | (x,0) ∉ closure C} :=
    isClosed_closure.isOpen_compl.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨A,C,ca,cc,stop,push⟩ := two_stops (embedded_on h.comp h.cont h.inj sub) c away
    (op (events k E 1)) (op (events k E (-1))) (rev.permit sub group)
  let z := stepY G δ A C (events k E 1) (events k E (-1))
  obtain ⟨r,m,thin⟩ := choose_scale z k
  obtain ⟨M,ap,sm,point⟩ := scaled_slide g p A C (events k E 1) (events k E (-1)) m
  let H := scaled z r
  have fix (x) (hx : x ∈ U) : H x = x := by
    simp [H,scaled,slideY,z,stepY_zero (stop hx).1 (stop hx).2]
  have u (i) (mi : i ∈ I) : M (f i) = G (H (k i)) := by
    rw [← show G (k i) = f i from e mi]
    exact point _
  have same (i) (mi : i ∈ S) : M (f i) ≠ f i := by
    intro eq
    have stay : H (k i) = k i := G.injective (((u _ (sub mi)).symm.trans eq).trans (e (sub mi)).symm)
    have v : (k i).2.2 + r * z (k i) = (k i).2.2 := congrArg (fun x => x.2.2) stay
    rcases push i mi with ⟨ok,l,t⟩|⟨ok,l,t⟩
    · have pos : 0 < z (k i) := stepY_rise G.continuous p (by rwa [ca.closure_eq]) t ok _
      exact (lt_add_of_pos_right _ (mul_pos m.1 pos)).ne' v
    have neg : z (k i) < 0 := stepY_fall G.continuous p l (by rwa [cc.closure_eq]) ok _
    exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg m.1 neg)).ne v
  have strict (i j : ℝ) (d : (i,j) ∈ E) (hy : k j ∈ U) :
      ((k i).2.2 < (k j).2.2 → (H (k i)).2.2 < (H (k j)).2.2) ∧
      ((k j).2.2 < (k i).2.2 → (H (k j)).2.2 < (H (k i)).2.2) := by
    constructor
    · intro lt
      exact scaled_gap (E := events k E 1) (F := events k E (-1)) m lt
        (.inr (rising_event d lt)) (.inl (stop hy).2) G δ
    intro gt
    exact scaled_gap (E := events k E 1) (F := events k E (-1)) m gt
      (.inl (stop hy).1) (.inr (falling_event d gt)) G δ
  have ko : KeepsOrder k (M ∘ f) P Q := by
    intro i j v
    simp only [Function.comp_apply,u _ (h.first v.1),u _ (h.last v.2.1),b]
    cases low
    · exact strict i j v (q j (subset_closure v.2.1))
    exact (strict j i v (q i (subset_closure v.1))).symm
  refine ⟨M,⟨ap,sm,?_,?_,?_,same,?_,?_⟩,ko⟩
  · intro x r
    obtain ⟨x,rfl⟩ := G.surjective x
    change M (G x) = G x
    exact (point x).trans (congrArg G (fix x (Or.inl r)))
  · intro j mj
    rw [Function.comp_apply,u j (inside mj),fix _ (q j mj)]
    exact e (inside mj)
  · intro i mi
    rw [u i mi,b,s.fixed mi]
    rfl
  · intro i mi j mj lo eq
    have d := congrArg Prod.snd eq
    rw [u i (h.first mi),u j (h.last mj),b,b] at eq
    rw [u i (h.first mi),u j (h.last mj),lt_iff_not_ge,a _ _ eq] at lo
    have hx := congrArg Prod.fst eq
    have y : (i,j) ∈ tests k P Q := ⟨mi,mj,lt_of_not_ge lo,hx⟩
    have ord := ko i j y
    have val : (k i).2.2 = (k j).2.2 := le_antisymm
      (le_of_not_gt fun l => (ord.2 l).ne d.symm) (le_of_not_gt fun l => (ord.1 l).ne d)
    have fixed (t) (ht : t ∈ I) (v : (H (k t)).2.2 = (k t).2.2) :
        M (f t) = f t ∧ t ∉ S := by
      have r : H (k t) = k t := Prod.ext rfl (Prod.ext rfl v)
      have fx : M (f t) = f t := by rw [u _ ht,r]; exact e ht
      exact ⟨fx,fun g => same t g fx⟩
    cases low
    · rw [fix _ (q j (subset_closure mj))] at eq
      exact fixed i (h.first mi) ((congrArg Prod.snd eq).trans val.symm)
    rw [fix _ (q i (subset_closure mi))] at eq
    exact fixed j (h.last mj) ((congrArg Prod.snd eq.symm).trans val)
  intro L R incl t v
  have tk := fun u => thin_on (fun i mi => s.fixed (incl mi)) (t u)
  apply thin_on _ (thin L R tk v)
  intro i mi
  rw [Function.comp_apply,Function.comp_apply,u i (incl mi),b]

theorem Pieces.submotion (h : Pieces k I P Q)
    (s : LowerBy k f I) (cf : IsClosed F) (p : 0 < δ)
    (sub : S ⊆ I) (out : ∀ i ∈ S, i ∉ closure Q ∧ f i ∉ F)
    (group : groupSigns k (tests k P Q) S) :
    ∃ M, Partial M f I P Q S F δ := by
  obtain ⟨M,b,_⟩ := h.strong_motion false s cf p sub out group
  exact ⟨M,b⟩

theorem Pieces.before (h : Pieces k I P Q) (s : LowerBy k f I)
    (cf : IsClosed F) (p : 0 < δ)
    (out : ∀ i ∈ conflicts k P Q, i ∉ closure Q ∧ f i ∉ F) (can : clearable k P Q) :
    ∃ M : Strip ≃ₜ Strip, Made M ∧ Small M δ ∧ EqOn M id F ∧
      EqOn (M ∘ f) f Q ∧ WholeBefore (M ∘ f) P Q := by
  obtain ⟨M,a⟩ := h.submotion (S := conflicts k P Q) s cf p (fun _ m => h.first m.1) out
    (h.signs (fun i m => (out i m).1) can)
  refine ⟨M,a.appr,a.short,a.fixed,a.lock.mono subset_closure,?_⟩
  intro i mi j mj eq
  by_contra! lt
  obtain ⟨si,no⟩ := a.remains i mi j mj lt eq
  have sj : M (f j) = f j := a.lock (subset_closure mj)
  simp only [Function.comp_apply,si,sj] at eq lt
  rw [s.fixed (h.first mi),s.fixed (h.last mj)] at eq
  exact no ⟨mi,j,mj,(s.before (h.last mj) (h.first mi) eq.symm).mp lt,eq⟩

end
end Tame.Flow

end
