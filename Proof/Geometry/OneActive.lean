module

public import TwoSides

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Rear
open Set Topology Filter TopologicalSpace Sides
noncomputable section
variable (K : Knot) {τ : ℝ}
    {P : Set Space}

abbrev Contact := Option (Fin 3 → Bool)

def fits (P : Set Space) (i j : Fin 4) (l : Fin 3) (m : Fin 4)
    (u : Contact) (x y : FrameBase τ × LineParam) : Prop :=
  match u with
  | none => vertices K 0 x.1 m ∈ K.activeImage P
  | some b => ∀ k, sign (b k) (form l k (vertices K 0 x.1 i) (vertices K 0 x.1 j)
      (vertices K 0 y.1 m) - form l k (vertices K 0 x.1 i) (vertices K 0 x.1 j) (vertices K 0 x.1 i))

private theorem fits_near (A : PlaneEquation P) {x : FrameBase τ × LineParam} {i j : Fin 4} {l : Fin 3}
    (lt : vertices K 0 x.1 i l < vertices K 0 x.1 j l) (m n : Fin 4)
    (hn : vertices K 0 x.1 n ∈ P) (ne : vertices K 0 x.1 n ≠ vertices K 0 x.1 m)
    (hm : vertices K 0 x.1 m ∈ K.activeImage P ∨ WeakPlaneSide K P (vertices K 0 x.1 n) (clock 0 x.1 m))
    (pair : m = i ∧ n = j ∨ m = j ∧ n = i) :
    ∃ u, ∀ᶠ y in 𝓝 x, fits K P i j l m u x y := by
  rcases hm with active|weak
  · exact ⟨none,Eventually.of_forall fun _ => active⟩
  let F (k) := form l k (vertices K 0 x.1 i) (vertices K 0 x.1 j)
  have same (k) : F k (vertices K 0 x.1 n) = F k (vertices K 0 x.1 i) ∧
      F k (K.curve (clock 0 x.1 m)) = F k (vertices K 0 x.1 i) := by
    rw [clock_vertices]
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨equal _ _ _ _ lt,rfl⟩
    exact ⟨rfl,equal _ _ _ _ lt⟩
  rw [← clock_vertices K 0 x.1 m] at ne
  choose b hb using fun k => transfer A hn ne weak (F k) _ (same k).1 (same k).2
  refine ⟨some b,?_⟩
  filter_upwards [((clock_continuous 0 m).comp (continuous_fst (Y := LineParam))).continuousAt (x := x) |>.eventually
    (eventually_all.mpr hb)] with y hy k
  simpa only [Function.comp_apply,clock_vertices] using hy k

private theorem fits_closed {i j m : Fin 4} {l : Fin 3} (u : Contact)
    {S U : Set (FrameBase τ × LineParam)} (cs : IsClosed S)
    (lt : ∀ x ∈ S, vertices K 0 x.1 i l < vertices K 0 x.1 j l) :
    IsClosed {x ∈ S | ∀ y ∈ U, fits K P i j l m u x y} := by
  have cv (a) : Continuous fun z : FrameBase τ × LineParam => vertices K 0 z.1 a :=
    (continuous_apply a).comp ((vertices_continuous K 0).comp continuous_fst)
  apply isClosed_iff_frequently.mpr
  intro x hx
  have xs := isClosed_iff_frequently.mp cs x (hx.mono fun _ h => h.1)
  refine ⟨xs,fun y hy => ?_⟩
  cases u with
  | none =>
    exact isClosed_iff_frequently.mp ((K.activeImage_compact P).isClosed.preimage (cv m))
      x (hx.mono fun _ h => h.2 y hy)
  | some b =>
    intro k
    have c (a r) : ContinuousAt (fun z : FrameBase τ × LineParam => vertices K 0 z.1 a r) x :=
      ((coord r).continuous_of_finiteDimensional.comp (cv a)).continuousAt
    have sl : ContinuousAt (fun z : FrameBase τ × LineParam =>
        slope l k (vertices K 0 z.1 i) (vertices K 0 z.1 j)) x :=
      ((c j k).sub (c i k)).div ((c j l).sub (c i l)) (sub_ne_zero.mpr (lt x xs).ne')
    have cont : ContinuousAt (fun z : FrameBase τ × LineParam =>
        form l k (vertices K 0 z.1 i) (vertices K 0 z.1 j) (vertices K 0 y.1 m) -
        form l k (vertices K 0 z.1 i) (vertices K 0 z.1 j) (vertices K 0 z.1 i)) x :=
      (continuousAt_const.sub (sl.mul continuousAt_const)).sub
        ((c i k).sub (sl.mul (c i l)))
    have freq := hx.mono fun _ h => h.2 y hy k
    unfold sign at freq ⊢
    by_cases h : b k = true
    · simp only [ite_eq_left h] at freq ⊢
      exact le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds cont freq
    simp only [ite_eq_right h] at freq ⊢
    exact le_of_tendsto_of_tendsto_of_frequently cont tendsto_const_nhds freq

private theorem contacts_small (A : PlaneEquation P)
    {S : Set (FrameBase τ × LineParam)} {n : Bool → ℤ}
    (cs : IsCompact S) (win : S ⊆ qWindow K n)
    (on : ∀ x ∈ S, ∀ k, vertices K 0 x.1 k ∈ through K x.2)
    {i j : Fin 4} {l : Fin 3} (sep : ∀ x ∈ S, ∀ y ∈ S, vertices K 0 x.1 i l < vertices K 0 y.1 j l)
    (plane : ∀ x ∈ S, vertices K 0 x.1 i ∈ P ∧ vertices K 0 x.1 j ∈ P)
    {u v : Contact} (hi : ∀ x ∈ S, ∀ y ∈ S, fits K P i j l i u x y)
    (hj : ∀ x ∈ S, ∀ y ∈ S, fits K P i j l j v x y) :
    IsTotallyDisconnected (freeKey K '' S) := by
  classical
  have chord (x) (hx : x ∈ S) : axisLine (vertices K 0 x.1 i)
      (vertices K 0 x.1 j - vertices K 0 x.1 i) = through K x.2 :=
    chord_line (on x hx i) (on x hx j) (fun e =>
      (sep x hx x hx).ne (congrArg (fun z : Space => z l) e))
  apply small_of_countable_lines K cs win on
  intro B sub cb ne conn
  have lines (x) (hx : x ∈ B) : through K x.2 ⊆ P := by
    rw [← chord x (sub hx)]
    exact in_plane ⟨A.H,A.d,A.plane⟩ (plane x (sub hx)).1 (plane x (sub hx)).2
  have label (m) (e : ∀ x ∈ S, ∀ y ∈ S, fits K P i j l m none x y) :
      ∃ f : FrameBase τ × LineParam → Bool, ∀ x ∈ B, ∀ y ∈ B, f x = f y → vertices K 0 y.1 m = vertices K 0 x.1 m := by
    obtain ⟨a,b,ends⟩ := active_clock_ends K cb ne conn (sub.trans win) A.closed
      lines m (fun x h => e x (sub h) x (sub h))
    refine ⟨fun x => decide (clock 0 x.1 m = a),fun x hx y hy eq => ?_⟩
    rw [← clock_vertices,← clock_vertices]
    apply congrArg
    have sy : clock 0 x.1 m = a ↔ clock 0 y.1 m = a := by simpa using eq
    by_cases h : clock 0 x.1 m = a
    · exact (sy.mp h).trans h.symm
    exact ((ends y hy).resolve_left (mt sy.mpr h)).trans ((ends x hx).resolve_left h).symm
  have signs (m) {z} (e : ∀ x ∈ S, ∀ y ∈ S, fits K P i j l m z x y)
      (eq : ∀ x ∈ S, ∀ k, form l k (vertices K 0 x.1 i) (vertices K 0 x.1 j) (vertices K 0 x.1 m) =
        form l k (vertices K 0 x.1 i) (vertices K 0 x.1 j) (vertices K 0 x.1 i)) :
      ∃ (b : Fin 3 → Bool) (f : FrameBase τ × LineParam → Bool), ∀ x ∈ B, ∀ y ∈ B, f x = f y → ∀ k,
        sign (b k) (form l k (vertices K 0 x.1 i) (vertices K 0 x.1 j) (vertices K 0 y.1 m) -
          form l k (vertices K 0 x.1 i) (vertices K 0 x.1 j) (vertices K 0 x.1 i)) := by
    cases z with
    | some b => exact ⟨b,fun _ => true,fun x hx y hy _ => e x (sub hx) y (sub hy)⟩
    | none =>
      obtain ⟨f,p⟩ := label m e
      exact ⟨fun _ => true,f,fun x hx y hy fe k =>
        sub_nonneg.mpr (by rw [p x hx y hy fe,eq x (sub hx)])⟩
  obtain ⟨a,f,fa⟩ := signs i hi (fun _ _ _ => rfl)
  obtain ⟨b,g,gb⟩ := signs j hj (fun x hx k => equal _ _ _ _ (sep x hx x hx))
  let L (p : Bool × Bool) := {H | ∃ x ∈ B, (f x,g x) = p ∧ through K x.2 = H}
  have sublines : Prod.fst '' (freeKey K '' B) ⊆ lineCode '' (⋃ p, L p) := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,mem_iUnion.mpr ⟨_,x,hx,rfl,rfl⟩,rfl⟩
  refine Set.Countable.mono sublines (Set.Countable.image (countable_iUnion fun p =>
    Set.Subsingleton.countable ?_) _)
  rintro _ ⟨x,hx,rfl,rfl⟩ _ ⟨y,hy,e,rfl⟩
  obtain ⟨ef,eg⟩ := Prod.mk.inj e
  rw [← chord x (sub hx),← chord y (sub hy)]
  have lt (p) (hp : p ∈ B) (q) (hq : q ∈ B) := sep p (sub hp) q (sub hq)
  exact Sides.compare (u := a) (v := b) (lt x hx x hx) (lt y hy y hy)
    ⟨lt x hx y hy,lt y hy x hx,fun k => ⟨fa x hx y hy ef.symm k,gb x hx y hy eg.symm k⟩⟩
    ⟨lt y hy x hx,lt x hx y hy,fun k => ⟨fa y hy x hx ef k,gb y hy x hx eg k⟩⟩

theorem contacts_cover :
    ∃ E : Set (Set Data), E.Countable ∧ (∀ U ∈ E, IsCompact U ∧ IsTotallyDisconnected U) ∧
      ∀ x : FrameBase τ × LineParam, (∀ k, vertices K 0 x.1 k ∈ through K x.2) →
        ∀ P ∈ Support.planes K, ∀ i j : Fin 4, vertices K 0 x.1 i ≠ vertices K 0 x.1 j →
          vertices K 0 x.1 i ∈ P → vertices K 0 x.1 j ∈ P →
          (vertices K 0 x.1 i ∈ K.activeImage P ∨ WeakPlaneSide K P (vertices K 0 x.1 j) (clock 0 x.1 i)) →
          (vertices K 0 x.1 j ∈ K.activeImage P ∨ WeakPlaneSide K P (vertices K 0 x.1 i) (clock 0 x.1 j)) →
          freeKey K x ∈ ⋃₀ E := by
  letI : CompactSpace (Metric.sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : Countable (Support.planes K) := (Support.countable_planes K).to_subtype
  letI : Countable (countableBasis (FrameBase τ × LineParam)) := (countable_countableBasis _).to_subtype
  let J := (↥(Support.planes K) × Fin 4 × Fin 4 × Fin 3) ×
    (Bool → ℤ) × Contact × Contact × ↥(countableBasis (FrameBase τ × LineParam))
  let V (x : FrameBase τ × LineParam) := vertices K 0 x.1
  let separated : J → Prop := fun ((_,i,j,l),_,_,_,U) =>
    ∀ x ∈ closure U.val, ∀ y ∈ closure U.val, V x i l < V y j l
  let S : J → Set (FrameBase τ × LineParam) := fun ((p,i,j,l),n,u,v,U) =>
    closure U.val ∩ qWindow K n ∩ {x | freeMark K x = 0} ∩
      {x | V x i ∈ p.val ∧ V x j ∈ p.val} ∩
      {x | ∀ y ∈ closure U.val, fits K p.val i j l i u x y} ∩
      {x | ∀ y ∈ closure U.val, fits K p.val i j l j v x y}
  let D (p : {p : J // separated p}) := freeKey K '' S p.val
  refine ⟨range D,countable_range D,?_,?_⟩
  · rintro _ ⟨⟨⟨⟨p,i,j,l⟩,n,u,v,U⟩,sep⟩,rfl⟩
    obtain ⟨A⟩ := plane_equation p
    have cv (a) : Continuous fun x : FrameBase τ × LineParam => V x a :=
      (continuous_apply a).comp ((vertices_continuous K 0).comp continuous_fst)
    have cs : IsCompact (S ((p,i,j,l),n,u,v,U)) := by
      apply IsClosed.isCompact
      refine fits_closed K v (fits_closed K u ?_ ?_) ?_
      · exact ((isClosed_closure.inter (qWindow_closed K n)).inter
          (isClosed_eq ((freeKey_cont K).snd.fst.fst) continuous_const)).inter
          ((A.closed.preimage (cv i)).inter (A.closed.preimage (cv j)))
      · exact fun x h => sep x h.1.1.1 x h.1.1.1
      exact fun x h => sep x h.1.1.1.1 x h.1.1.1.1
    have sub : S ((p,i,j,l),n,u,v,U) ⊆ closure U.val := fun _ h => h.1.1.1.1.1
    refine ⟨cs.image (freeKey_cont K),contacts_small K A cs (n := n)
      (fun _ h => h.1.1.1.1.2) (fun x h => (freeMark_zero K x).mp h.1.1.1.2)
      (i := i) (j := j) (l := l) (fun x hx y hy => sep x (sub hx) y (sub hy))
      (fun _ h => h.1.1.2) (u := u) (v := v)
      (fun _ h y hy => h.1.2 y (sub hy)) (fun _ h y hy => h.2 y (sub hy))⟩
  intro x on P hp i j ne hi hj fi fj
  obtain ⟨A⟩ := plane_equation (K := K) ⟨P,hp⟩
  obtain ⟨n,hn⟩ := qWindow_cover K x
  obtain ⟨l,hl⟩ : ∃ l, V x i l ≠ V x j l := by
    by_contra! e
    exact ne (by ext k; exact e k)
  have cover (i j : Fin 4) (lt : V x i l < V x j l) (ij : V x i ≠ V x j)
      (hi : V x i ∈ P) (hj : V x j ∈ P)
      (fi : V x i ∈ K.activeImage P ∨ WeakPlaneSide K P (V x j) (clock 0 x.1 i))
      (fj : V x j ∈ K.activeImage P ∨ WeakPlaneSide K P (V x i) (clock 0 x.1 j)) :
      freeKey K x ∈ ⋃₀ range D := by
    obtain ⟨u,hu⟩ := fits_near K A lt i j hj ij.symm fi (Or.inl ⟨rfl,rfl⟩)
    obtain ⟨v,hv⟩ := fits_near K A lt j i hi ij fj (Or.inr ⟨rfl,rfl⟩)
    obtain ⟨a,la,al⟩ := exists_between lt
    have cv (m) : Continuous fun z : FrameBase τ × LineParam => V z m l :=
      (coord l).continuous_of_finiteDimensional.comp
        ((continuous_apply m).comp ((vertices_continuous K 0).comp continuous_fst))
    have near := ((cv i).tendsto x).eventually_lt_const la |>.and
      (((cv j).tendsto x).eventually_const_lt al)
    obtain ⟨U,hU,hx,sub⟩ := (isBasis_countableBasis _).exists_closure_subset (near.and (hu.and hv))
    let r : J := ((⟨P,hp⟩,i,j,l),n,u,v,⟨U,hU⟩)
    have sr : separated r := fun _ h _ g => (sub h).1.1.trans (sub g).1.2
    have mem : x ∈ S r :=
      ⟨⟨⟨⟨⟨subset_closure hx,hn⟩,(freeMark_zero K x).mpr on⟩,hi,hj⟩,
        fun _ h => (sub h).2.1⟩,fun _ h => (sub h).2.2⟩
    exact mem_sUnion.mpr ⟨D ⟨r,sr⟩,⟨⟨r,sr⟩,rfl⟩,mem_image_of_mem _ mem⟩
  exact hl.lt_or_gt.elim (fun h => cover i j h ne hi hj fi fj)
    (fun h => cover j i h ne.symm hj hi fj fi)

end
end Tame.Ray.Box.Rear

end
