module

public import Intrexagon.SameGuard

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {E F : ℝ → Prop} {a b p t k : ℝ} {C : Set ℝ} {J : Camera} {K : Knot}
  {X L : ℝ → ℝ} {m : Mode}

def RationalFree (X L : ℝ → ℝ) (p : ℝ) :=
  ∀ i j : ℚ, L i ≠ L j → ∀ w, value X L w p = 0 → value X L w i = 0 → value X L w j ≠ 0

theorem rational_generic (cx : Continuous X) (cl : Continuous L)
    (miss : ∀ w, Dense {p : C | value X L w p ≠ 0}) :
    ∀ᶠ p : C in residual C, RationalFree X L p := by
  let S : Set (Set ℝ) := range (fun i : ℚ => {(i:ℝ)})
  have no {w : Line} {x : ℝ} (e : value X L w x = 0) : ¬ Varies X L w {x} x := by
    rintro ⟨h,_⟩
    obtain ⟨y,hy,q⟩ := h.exists
    exact q.ne ((show y = x from hy).symm ▸ e)
  filter_upwards [clean_generic cx cl (show S.Countable from countable_range _) miss] with q h
  intro i j d w p a b
  exact (h.one (mem_range_self i) (mem_range_self j) p d rfl rfl a b).elim (no a) (no b)

theorem RationalFree.trace (h : RationalFree X L p) (cl : Continuous L) {w : Line}
    (p0 : value X L w p = 0)
    (u : TraceOf (fun i => value X L w i = 0) a)
    (v : TraceOf (fun i => value X L w i = 0) b) : L a = L b := by
  by_contra ne
  obtain ⟨i,e,n⟩ := u.rational ((cl.tendsto _).eventually (eventually_ne_nhds ne))
  obtain ⟨j,f,d⟩ := v.rational ((cl.tendsto _).eventually (eventually_ne_nhds (Ne.symm n)))
  exact h i j d.symm w p0 e f

structure Listed (J : Camera) (K : Knot) (p : ℝ) (m : Mode) : Prop where
  horizontal : RationalFree (J.X ∘ K.curve) (J.L ∘ K.curve) p
  depth : m = .plane → RationalFree (J.L ∘ K.curve) (J.Y ∘ K.curve) p

theorem Setting.listed (h : Setting J K t C m) : ∀ᶠ p : C in residual C, Listed J K p m := by
  have l := J.L.continuous.comp K.continuous
  have s := rational_generic (J.X.continuous.comp K.continuous) l h.1.misses
  cases m with
  | straight =>
    exact s.mono fun _ e => ⟨e,by intro j; cases j⟩
  | plane =>
    have y (i) (m : i ∈ C) : J.Y (K.curve i) = J.Y (K.curve t) := by
      simpa [signal,ray,sub_eq_zero] using (h.1.level _ m).self_of_nhds
    let A : Camera := ⟨J.X,J.L,J.Y⟩
    have f : Faithful A := fun u x l y => h.1.faithful u l x y
    have md (w : Line) : Dense {p : C | value (J.L ∘ K.curve) (J.Y ∘ K.curve) w p ≠ 0} := by
      apply Dense.mono _ (f.miss (K := K) (I := Ioo t (t+1)) h.2 y
        (0,w.1*J.Y (K.curve t)+w.2))
      intro p hp
      simp only [mem_ofPred_eq,value,A,Function.comp_apply,y p p.property,zero_mul,sub_zero] at hp ⊢
      rwa [← sub_sub] at hp
    filter_upwards [s,rational_generic l (J.Y.continuous.comp K.continuous) md] with p i j
    exact ⟨i,fun _ => j⟩

theorem TraceOf.and' (h : TraceOf E a) (u : ∀ᶠ x in 𝓝 a, F x) :
    TraceOf (fun i => E i ∧ F i) a :=
  (Frequently.and_eventually h u.eventually_nhds).mono fun _ q => q.1.and q.2

theorem RationalFree.rev (h : RationalFree X L p) :
    RationalFree (fun u => X (-u)) (fun u => L (-u)) (-p) := by
  intro i j u w a b c
  apply h (-i) (-j) _ w
  · simpa only [value,neg_neg] using a
  · simpa only [value,Rat.cast_neg] using b
  · simpa only [value,Rat.cast_neg] using c
  simpa only [Rat.cast_neg] using u

theorem Listed.back (h : Listed J K p m) : Listed J K.back (-p) m :=
  ⟨h.horizontal.rev,fun e => (h.depth e).rev⟩

theorem Listed.split (h : Listed J K p m) (f : Faithful J) : Split J K p := by
  intro i j a b l r e
  apply h.horizontal i j (marks_differ f a b l r e) (through J K p (proj J K p i).1) (sub_self _)
  · rw [through_apply]
    exact sub_eq_zero.mpr l.horiz
  rw [through_apply,e]
  exact sub_eq_zero.mpr r.horiz

theorem Bond.depth_ne (h : Bond J K p a b) :
    (J.L ∘ K.curve) a ≠ (J.L ∘ K.curve) b := by
  intro e
  apply h.lt.ne
  simp only [alt,Placed.ray,map_sub,show J.L (K.curve a) = J.L (K.curve b) from e]

theorem Listed.flat_level (h : Listed J K p m) (r : Bond J K p a b)
    (u : TraceOf (fun i => ordinate J K p i = k) a)
    (v : TraceOf (fun i => ordinate J K p i = k) b)
    (e : ordinate J K p b = k) : Distinguished J K p m k := by
  by_cases z : k = 0
  · exact ⟨Or.inl z,Or.inl z⟩
  cases m with
  | straight =>
    obtain ⟨i,fi⟩ := Frequently.exists u
    exact ⟨Or.inr rfl,Or.inr (Or.inl ⟨i,fi.self_of_nhds,fi.mono fun _ a => a.le⟩)⟩
  | plane =>
    let w : Line := (k⁻¹,J.L (K.curve p)-k⁻¹*J.Y (K.curve p))
    have on (i) (g : ordinate J K p i = k ∧ front J K p i) :
        value (J.L ∘ K.curve) (J.Y ∘ K.curve) w i = 0 := by
      have l := g.2.level_iff.mpr g.1
      rw [level_apply,Placed.ray,map_sub,map_sub] at l
      simp only [value,w,Function.comp_apply]
      field_simp
      linarith
    have y := (h.depth rfl).trace (J.Y.continuous.comp K.continuous) (w := w) (sub_self _)
      ((u.and' (r.low.near tendsto_const_nhds tendsto_id).1).mono on)
      ((v.and' (r.high.near tendsto_const_nhds tendsto_id).1).mono on)
    have x := r.low.level_iff.mpr (r.on.trans e)
    have d := r.high.level_iff.mpr e
    simp only [level_apply,Placed.ray,map_sub,Function.comp_apply] at x d y
    apply False.elim
    apply r.depth_ne
    apply mul_left_cancel₀ z
    simp only [Function.comp_apply]
    rw [y] at x
    linarith only [x,d]

end
end Tame.Level

end
