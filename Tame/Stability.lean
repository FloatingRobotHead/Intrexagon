module

public import Tame.Statement
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Filter
open scoped Topology NNReal

theorem AmbientIsotopic.refl (S : Set Space) : AmbientIsotopic S S :=
  ⟨fun _ => Homeomorph.refl _, continuous_snd, continuous_snd, fun _ => rfl, by simp⟩

theorem AmbientIsotopic.symm {S T : Set Space} (h : AmbientIsotopic S T) : AmbientIsotopic T S := by
  obtain ⟨F,hf,hi,h₀,h₁⟩ := h
  refine ⟨fun t => (F t).symm,hi,hf,?_,?_⟩
  · intro x
    apply (F 0).injective
    simpa using (h₀ x).symm
  · rw [← h₁, Set.image_image]; simp

theorem AmbientIsotopic.trans {S T U : Set Space} (h : AmbientIsotopic S T)
    (k : AmbientIsotopic T U) : AmbientIsotopic S U := by
  obtain ⟨F,hf,hi,h₀,h₁⟩ := h
  obtain ⟨G,hg,hj,g₀,g₁⟩ := k
  refine ⟨fun t => (F t).trans (G t), hg.comp (continuous_fst.prodMk hf),
    hi.comp (continuous_fst.prodMk hj), ?_, ?_⟩
  · intro x; exact (congrArg _ (h₀ x)).trans (g₀ x)
  · exact (Set.image_image (⇑(G ⟨1,by constructor <;> norm_num⟩)) (⇑(F ⟨1,by constructor <;> norm_num⟩)) S).symm.trans ((congrArg _ h₁).trans g₁)

def AmbientIsotopicFixing (fixed S T : Set Space) : Prop :=
  ∃ H : Time → Space ≃ₜ Space,
    Continuous (fun z : Time × Space => H z.1 z.2) ∧
    Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
    (∀ x, H 0 x = x) ∧
    (∀ t x, x ∈ fixed → H t x = x) ∧
    H 1 '' S = T

theorem AmbientIsotopicFixing.forget {fixed S T : Set Space}
    (h : AmbientIsotopicFixing fixed S T) : AmbientIsotopic S T := by
  obtain ⟨H, forward, inverse, start, _, finish⟩ := h
  exact ⟨H, forward, inverse, start, finish⟩

theorem continuous_fixed {B E : Type*} [TopologicalSpace B] [MetricSpace E] [CompleteSpace E]
    [Nonempty E] (f : B → E → E) {c : ℝ≥0} (hc : ∀ b, ContractingWith c (f b))
    (hb : ∀ x, Continuous (fun b => f b x)) :
    Continuous fun b => (hc b).fixedPoint (f b) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let x := (hc z).fixedPoint (f z)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg)
    (g := fun b => dist x (f b x) / (1-(c:ℝ)))
  · intro b
    rw [dist_comm]
    exact (hc b).dist_fixedPoint_le x
  · have e : f z x = x := (hc z).fixedPoint_isFixedPt.eq
    exact ((continuous_const.dist (hb x)).div_const _).tendsto' z _ (by simp [e])

theorem small_displacement_motion {d : Space → Space} {c : ℝ≥0} (hc : c < 1)
    (hd : LipschitzWith c d) : ∃ H : Time → Space ≃ₜ Space,
    Continuous (fun z : Time × Space => H z.1 z.2) ∧
    Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
    ∀ t x, H t x=x+(t:ℝ) • d x := by
  let F (t : Time) (x : Space) := x + (t:ℝ) • d x
  let f (z : Time × Space) (x : Space) := z.2 - (z.1:ℝ) • d x
  have contr (z : Time × Space) : ContractingWith c (f z) := by
    refine ⟨hc,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    calc
      dist (f z x) (f z y) = ‖(z.1:ℝ)‖ * dist (d x) (d y) := by
        simp [f,dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub,norm_smul,norm_sub_rev]
      _ ≤ 1 * dist (d x) (d y) :=
        mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs, abs_of_nonneg z.1.2.1] using z.1.2.2) dist_nonneg
      _ ≤ _ := by simpa using hd.dist_le_mul x y
  let inv (z : Time × Space) := (contr z).fixedPoint (f z)
  have fixed (z : Time × Space) : f z (inv z) = inv z := (contr z).fixedPoint_isFixedPt.eq
  have ci : Continuous inv := continuous_fixed f contr (fun _ => by dsimp [f]; fun_prop)
  have cf : Continuous (fun z : Time × Space => F z.1 z.2) := by
    have := hd.continuous
    dsimp [F]; fun_prop
  let H (t : Time) : Space ≃ₜ Space := {
    toFun := F t
    invFun := fun y => inv (t,y)
    left_inv := fun x => ((contr (t,F t x)).fixedPoint_unique (x := x) (by simp [f,F,Function.IsFixedPt])).symm
    right_inv := fun y => by
      have e := fixed (t,y)
      change y - (t:ℝ) • d (inv (t,y)) = inv (t,y) at e
      exact (eq_add_of_sub_eq e).symm
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := ci.comp (continuous_const.prodMk continuous_id) }
  exact ⟨H,cf,ci,fun _ _ => rfl⟩

theorem small_displacement_fixing {d : Space → Space} {c : ℝ≥0} (hc : c < 1)
    (hd : LipschitzWith c d) (S fixedSet : Set Space) (zeros : ∀ x ∈ fixedSet, d x = 0) :
    AmbientIsotopicFixing fixedSet S ((fun x => x + d x) '' S) := by
  obtain ⟨H,cf,ci,eq⟩ := small_displacement_motion hc hd
  refine ⟨H,cf,ci,?_,?_,?_⟩
  · intro x; simp [eq]
  · intro t x hx; simp [eq,zeros x hx]
  · have last : ⇑(H ⟨1,by constructor <;> norm_num⟩)=(fun x => x+d x) := by funext x; simp [eq]
    exact congrArg (fun e : Space → Space => e '' S) last

namespace Interpolation
def indicator (a z : Fin 6) : ℝ := if a=z then 1 else 0
end Interpolation
open Interpolation
theorem hexagon_stability_of_weights (V : Fin 6 → Space) (emb : Function.Injective (polygonMap V))
    (weights : ∀ a : Fin 6, ∃ (C : ℝ≥0) (w : Space → ℝ), LipschitzWith C w ∧
      ∀ (i : Fin 6) (s : Ico (0:ℝ) 1), w (polygonMap V (i,s)) =
        (1-s.val)*indicator a i+s.val*indicator a (i+1)) :
    ∀ᶠ w : Fin 6 → Space in 𝓝 V, Function.Injective (polygonMap w) ∧
      AmbientIsotopic (range (polygonMap V)) (range (polygonMap w)) := by
  classical
  choose C u hu values using weights
  let cost (w : Fin 6 → Space) : ℝ≥0 := ∑ i, C i * ‖w i - V i‖₊
  have hc : Continuous cost := by dsimp [cost]; fun_prop
  have zero : cost V = 0 := by simp [cost]
  have small : ∀ᶠ w in 𝓝 V, cost w < 1 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simp [zero])
  filter_upwards [small] with w hw
  let d (x : Space) : Space := ∑ i, u i x • (w i - V i)
  have hd : LipschitzWith (cost w) d := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm,d,← Finset.sum_sub_distrib,← sub_smul]
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ i, ((C i : ℝ) * ‖x-y‖) * ‖w i - V i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simpa only [dist_eq_norm] using (hu i).dist_le_mul x y
      _ = _ := by simp [cost,Finset.sum_mul]; apply Finset.sum_congr rfl; intros; exact mul_right_comm ..
  have endpoint (q : Fin 6 × Ico (0:ℝ) 1) :
      polygonMap V q + d (polygonMap V q) = polygonMap w q := by
    obtain ⟨i,s⟩ := q
    have select (k : Fin 6) : ∑ a, indicator a k • (w a-V a) = w k-V k := by
      simp [Interpolation.indicator,ite_smul]
    have de : d (polygonMap V (i,s)) =
        (1-s.val) • (w i - V i) + s.val • (w (i+1) - V (i+1)) := by
      simp only [d,values,add_smul,mul_smul,Finset.sum_add_distrib,←Finset.smul_sum]
      exact congrArg₂ (· + ·) (congrArg _ (select i)) (congrArg _ (select (i+1)))
    rw [de]
    simp only [polygonMap,edge,smul_sub]
    rw [add_add_add_comm,add_sub_cancel,add_sub_cancel]
  obtain ⟨H,cf,ci,eq⟩ := small_displacement_motion hw hd
  have ends : H 1 ∘ polygonMap V = polygonMap w := by
    funext q
    simpa only [Function.comp_apply,eq,Icc.coe_one,one_smul] using endpoint q
  rw [←ends,range_comp]
  exact ⟨(H 1).injective.comp emb,H,cf,ci,fun x => by simp [eq],rfl⟩

noncomputable section

noncomputable def weight (h : Fin 6 → ℝ) (i : Fin 6) (s : ℝ) : ℝ :=
  (1-s)*h i+s*h (i+1)

private theorem ratio_bound {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (f g : X → ℝ) (cf : Continuous f) (cg : Continuous g) (pos : ∀ x, 0<g x) :
    ∃ C : ℝ≥0, ∀ x, f x ≤ C*g x := by
  obtain ⟨a,_,greatest⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (univ : Set X).Nonempty)
    (cf.div cg (fun x => (pos x).ne')).continuousOn
  refine ⟨Real.toNNReal (f a/g a),fun x => ?_⟩
  apply (div_le_iff₀ (pos x)).mp
  exact (greatest (mem_univ x)).trans (Real.le_coe_toNNReal _)

noncomputable def stabilityCanon (i : Fin 6) (s : Time) : Fin 6 × Ico (0:ℝ) 1 :=
  if h : (s:ℝ)<1 then (i,⟨s,s.property.1,h⟩) else (i+1,⟨0,by constructor <;> norm_num⟩)

private theorem stabilityCanon_eq (v : Fin 6 → Space) (i : Fin 6) (s : Time) :
    polygonMap v (stabilityCanon i s)=edge (v i) (v (i+1)) s := by
  unfold stabilityCanon; split_ifs with h
  · rfl
  · rw [le_antisymm s.property.2 (le_of_not_gt h)]; simp [polygonMap,edge]

private theorem corner_bound (h : Fin 6 → ℝ) (v : Fin 6 → Space)
    (emb : Function.Injective (polygonMap v)) (i : Fin 6) :
    ∃ C : ℝ≥0, ∀ s t : Time, |weight h i s-weight h (i+1) t| ≤
      C*dist (edge (v i) (v (i+1)) s) (edge (v (i+1)) (v (i+1+1)) t) := by
  let f (w : Time) := |weight h i w-weight h (i+1) w|
  let g (w : Time) := dist (edge (v i) (v (i+1)) w) (edge (v (i+1)) (v (i+1+1)) w)
  have pos (w : Time) : 0 < g w := by
    apply dist_pos.mpr
    intro e
    have bad := congrArg Prod.fst (emb ((stabilityCanon_eq v i w).trans
      (e.trans (stabilityCanon_eq v (i+1) w).symm)))
    simp only [stabilityCanon] at bad
    split_ifs at bad <;> simp at bad
  obtain ⟨C,bound⟩ := ratio_bound f g (by dsimp [f,weight]; fun_prop)
    (by dsimp [g,edge]; fun_prop) pos
  refine ⟨C,fun s t => ?_⟩

  let k := 1-(s:ℝ)+t
  have a := sub_nonneg.mpr s.property.2
  have b := t.property.1
  let w : Time := ⟨t/k,div_nonneg b (add_nonneg a b),
    div_le_one_of_le₀ (le_add_of_nonneg_left a) (add_nonneg a b)⟩
  have wt : k*w.val = t := by
    rcases eq_or_ne k 0 with e|e
    · rw [e,zero_mul,((add_eq_zero_iff_of_nonneg a b).mp e).2]
    exact mul_div_cancel₀ _ e
  have ws : k*(1-w.val) = 1-s := by rw [mul_sub,mul_one,wt]; exact add_sub_cancel_right _ _
  have scale {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (x y z : X) :
      ((1-s.val) • x + s.val • y) - ((1-t.val) • y + t.val • z) =
        k • (((1-w.val) • x + w.val • y) - ((1-w.val) • y + w.val • z)) := by
    simp only [← AffineMap.lineMap_apply_module]
    rw [← AffineMap.lineMap_apply_one_sub y x,← AffineMap.lineMap_apply_one_sub y x w.val]
    simp only [AffineMap.lineMap_apply_module',add_sub_add_right_eq_sub,smul_sub k,
      smul_smul,wt,ws]
  have num := scale (h i) (h (i+1)) (h (i+1+1))
  simp only [smul_eq_mul] at num
  have den := scale (v i) (v (i+1)) (v (i+1+1))
  have q := bound w
  unfold f g weight edge at q
  unfold weight edge
  rw [dist_eq_norm] at q ⊢
  rw [num,den,abs_mul,norm_smul,Real.norm_eq_abs,mul_left_comm]
  exact mul_le_mul_of_nonneg_left q (abs_nonneg _)

private theorem pair_bound (h : Fin 6 → ℝ) (v : Fin 6 → Space) (emb : Function.Injective (polygonMap v)) (i j : Fin 6) :
    ∃ C : ℝ≥0, ∀ s t : Time, |weight h i s-weight h j t| ≤
      C*dist (edge (v i) (v (i+1)) s) (edge (v j) (v (j+1)) t) := by
  by_cases eq : i=j
  · subst j
    have ne : i+1 ≠ i := fun e => one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))
    have nz := dist_pos.mpr ((vertices_distinct emb).ne ne.symm)
    refine ⟨⟨dist (h i) (h (i+1))/dist (v i) (v (i+1)),div_nonneg dist_nonneg nz.le⟩,fun s t => ?_⟩
    have e (u : ℝ) : weight h i u = AffineMap.lineMap (h i) (h (i+1)) u :=
      (AffineMap.lineMap_apply_module (h i) (h (i+1)) u).symm
    rw [← Real.dist_eq,e,e]
    rw [dist_lineMap_lineMap,edge,edge,← AffineMap.lineMap_apply_module,
      ← AffineMap.lineMap_apply_module,dist_lineMap_lineMap,mul_left_comm]
    exact le_of_eq (congrArg _ (div_mul_cancel₀ _ nz.ne').symm)
  by_cases ij : i+1=j
  · subst j; exact corner_bound h v emb i
  by_cases ji : j+1=i
  · subst i; obtain ⟨C,h⟩ := corner_bound h v emb j
    exact ⟨C,fun s t => by rw [abs_sub_comm,dist_comm]; exact h t s⟩
  let f (p : Time × Time) := |weight h i p.1-weight h j p.2|
  let g (p : Time × Time) := dist (edge (v i) (v (i+1)) p.1) (edge (v j) (v (j+1)) p.2)
  have pos (p : Time × Time) : 0<g p := by
    apply dist_pos.mpr; intro meet
    have e := congrArg Prod.fst (emb ((stabilityCanon_eq v i _).trans (meet.trans (stabilityCanon_eq v j _).symm)))
    simp only [stabilityCanon] at e
    split_ifs at e <;> simp only at e <;> first | exact eq e | exact ij e | exact ji e.symm | exact eq (add_right_cancel e)
  obtain ⟨C,h⟩ := ratio_bound f g (by dsimp [f,weight]; fun_prop) (by dsimp [g,edge]; fun_prop) pos
  exact ⟨C,fun s t => h (s,t)⟩

private theorem vertex_weight (h : Fin 6 → ℝ) (v : Fin 6 → Space) (emb : Function.Injective (polygonMap v)) :
    ∃ (C : ℝ≥0) (f : Space → ℝ), LipschitzWith C f ∧
      ∀ (i : Fin 6) (s : Ico (0:ℝ) 1), f (polygonMap v (i,s))=weight h i s := by
  classical
  let P := polygonMap v
  let u (x : Space) := if hx : x∈range P then weight h hx.choose.1 hx.choose.2 else 0
  have exactAt (q : Fin 6 × Ico (0:ℝ) 1) : u (P q)=weight h q.1 q.2 := by
    have h := mem_range_self (f:=P) q
    dsimp only [u]; rw [dite_eq_left h,emb h.choose_spec]
  choose c hc using pair_bound h v emb
  let C : ℝ≥0 := Finset.univ.sup (fun ij : Fin 6 × Fin 6 => c ij.1 ij.2)
  have lip : LipschitzOnWith C u (range P) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨⟨i,s⟩,rfl⟩ _ ⟨⟨j,t⟩,rfl⟩
    rw [exactAt,exactAt,Real.dist_eq]
    apply (hc i j ⟨s,s.property.1,s.property.2.le⟩ ⟨t,t.property.1,t.property.2.le⟩).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.le_sup (f:=fun ij : Fin 6 × Fin 6 => c ij.1 ij.2) (Finset.mem_univ (i,j)))) dist_nonneg
  obtain ⟨f,lf,agree⟩ := lip.extend_real
  exact ⟨C,f,lf,fun i s => (agree (mem_range_self (f:=P) (i,s))).symm.trans (exactAt _)⟩

theorem embedded_hexagon_stable (v : Fin 6 → Space) (emb : Function.Injective (polygonMap v)) :
    ∀ᶠ w in 𝓝 v, Function.Injective (polygonMap w) ∧
      AmbientIsotopic (range (polygonMap v)) (range (polygonMap w)) := by
  exact hexagon_stability_of_weights v emb fun a => vertex_weight (indicator a) v emb

theorem embedded_hexagon_path (v : Time → Fin 6 → Space) (cv : Continuous v)
    (emb : ∀ t, Function.Injective (polygonMap (v t))) :
    AmbientIsotopic (range (polygonMap (v 0))) (range (polygonMap (v 1))) := by
  let P (t : Time) := range (polygonMap (v t))
  let S := {t : Time | AmbientIsotopic (P 0) (P t)}
  have near (t : Time) : ∀ᶠ s in 𝓝 t, AmbientIsotopic (P t) (P s) :=
    (cv.continuousAt.eventually (embedded_hexagon_stable _ (emb t))).mono (fun _ h => h.2)
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr (fun t yes => (near t).mono (fun _ h => yes.trans h))
  have hc : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr (fun t no => (near t).mono (fun _ h yes => no (yes.trans h.symm)))
  have all := (show IsClopen S from ⟨isOpen_compl_iff.mp hc,ho⟩).eq_univ
    (show S.Nonempty from ⟨0,AmbientIsotopic.refl _⟩)
  exact (show (1:Time)∈S by rw [all]; trivial)

theorem TrefoilHexagon.stable {v : Fin 6 → Space} (h : TrefoilHexagon v) :
    ∀ᶠ w in 𝓝 v, TrefoilHexagon w := by
  obtain ⟨emb, m, iso⟩ := h
  filter_upwards [embedded_hexagon_stable v emb] with w hw
  exact ⟨hw.1, m, hw.2.symm.trans iso⟩

namespace Lift.Chamber

def mix (t : Time) (x y : ℝ) := (1 - (t : ℝ)) * x + (t : ℝ) * y

theorem mix_lt (t : Time) {a b c d : ℝ} (ac : a < c) (bd : b < d) :
    mix t a b < mix t c d := by
  unfold mix
  rcases t.property.1.eq_or_lt with e|l
  · simpa [← e] using ac
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left ac.le (sub_nonneg.mpr t.property.2))
    (mul_lt_mul_of_pos_left bd l)

theorem mix_pos (t : Time) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < mix t x y := by
  simpa [mix] using mix_lt t hx hy

end Lift.Chamber

end
end Tame

end
