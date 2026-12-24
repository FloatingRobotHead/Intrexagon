module

public import Intrexagon.Ejection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def withinBands (R : ℝ → ℝ → Prop) (W : Set ℝ) (s t : ℝ) := s ∈ W ∧ t ∈ W ∧ R s t

variable {f : ℝ → Strip} {I : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip}
  {D K O T : Set Z} {s t δ : ℝ} {u : Z} {x : Strip} {M : Strip ≃ₜ Strip}
variable {ι : Type} {A : ι → Set ℝ} {h : Profile ι} {G : ι → Z ≃ₜ Z}
  {i j : ι}
variable {U : Set Z} {B W : Set ℝ} {Y J : Set ι}

theorem Stage.eject (a : Stage f I (withinBands R W) F D A h)
    (g : Run O u (fun i => Tip.shadow f (A i)) Y J (links (Needed (withinBands R W) A)) U G)
    (w : ∀ i ∈ J, A i ⊆ W)
    (target : ∀ i, (A i ∩ B).Nonempty → i ∈ Y ∩ J) (touch : u ∈ closure U)
    (c : ContinuousOn f I) (hI : OrdConnected I) (q : ∀ x, Thin f I x)
    (d : closure O ⊆ D) (m : u ∈ D) (p : Placed O h G M)
    (protect : ∀ i j, ∀ s ∈ A i, ∀ t ∈ A j, R s t → G i (f s).2 = G j (f t).2 →
      (i ∈ J ∧ j ∈ J) ∨ (G i = Homeomorph.refl Z ∧ G j = Homeomorph.refl Z) ∨
      G i (f s).2 ∈ closure U) :
    Eject f I R F u B M ∧ ∀ s ∈ visits f I u, s ∉ W → Still f I M s := by
  have k : O ⊆ D := subset_closure.trans d
  have stay (x : Strip) : (M x).2 ∈ D ↔ x.2 ∈ D :=
    stays_in_patch (fun x m => p.outside x (fun v => m (k v)))
  have y := p.safe (fun x v t => a.safe _ v (k t))
  have keep : ∀ s ∈ I, ∀ t ∈ I, R s t → (M (f s)).2 = (M (f t)).2 →
      Still f I M s ∧ Still f I M t := by
    intro s ms t mt r e
    have eq : (f s).2 ∈ D ↔ (f t).2 ∈ D := by rw [← stay,e,stay]
    by_cases z : (f s).2 ∈ D
    · obtain ⟨i,l,v⟩ := a.locate s ms z
      obtain ⟨j,n,u⟩ := a.locate t mt (eq.mp z)
      have si := p.plateau i (f s) (v.self_of_nhdsWithin ms)
      have tj := p.plateau j (f t) (u.self_of_nhdsWithin mt)
      have e' := si.symm.trans (e.trans tj)
      suffices Germ (G i) (f s).2 ∧ Germ (G j) (f t).2 from
        ⟨p.still c ms v this.1,p.still c mt u this.2⟩
      rcases protect i j s l t n r e' with ⟨hi,hj⟩|⟨hi,hj⟩|z
      · exact g.keeps i hi j hj (Or.inl ⟨s,l,t,n,w _ hi l,w _ hj n,r⟩)
          _ ⟨s,l,rfl⟩ _ ⟨t,n,rfl⟩ e'
      · rw [hi,hj]
        exact ⟨Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => rfl⟩
      exact ⟨(g.step i).fix _ ⟨s,l,rfl⟩ z,(g.step j).fix _ ⟨t,n,rfl⟩ (e' ▸ z)⟩
    exact ⟨p.still_out c ms (fun n => z (d n)),p.still_out c mt (fun n => z (eq.mpr (d n)))⟩
  have sw : Sweep f I R F O ∅ M := by
    refine ⟨p.approx,p.height,y,p.outside,fun _ => a.chart k p,?_⟩
    intro s hs t ht r e
    obtain ⟨v,n⟩ := keep s hs t ht r e
    exact ⟨v.at_point hs,n.at_point ht,notMem_empty _⟩
  refine ⟨⟨p.approx,p.height,y,sw.thin q hI,?_,keep⟩,?_⟩
  · intro s hs z
    obtain ⟨i,l,v⟩ := a.locate s hs ((stay _).mp (z.symm ▸ m))
    have e := (p.plateau i (f s) (v.self_of_nhdsWithin hs)).symm.trans z
    exact ⟨fun n => g.clear _ (target _ ⟨s,l,n⟩) ⟨_,⟨s,l,rfl⟩,e⟩,
      p.still c hs v ((g.step i).fix _ ⟨s,l,rfl⟩ (e.symm ▸ touch))⟩
  rintro s ⟨hs,e⟩ n
  obtain ⟨i,l,v⟩ := a.locate s hs (e.symm ▸ m)
  refine p.still c hs v ?_
  rw [g.off _ (fun a => n (w _ a l))]
  exact Eventually.of_forall fun _ => rfl

theorem thin_join {X : Type} [TopologicalSpace X] {P Q : Set X}
    (a : Graph.Thin P) (b : Graph.Thin Q) : Graph.Thin (P ∪ Q) := by
  obtain ⟨H,c,v⟩ := a
  obtain ⟨K,d,w⟩ := b
  apply Graph.thin_of_boxes (Sum.elim H K)
  rintro x (m|m)
  · obtain ⟨i,y⟩ := mem_iUnion.mp (v m)
    exact ⟨Sum.inl i,y,c i⟩
  obtain ⟨i,y⟩ := mem_iUnion.mp (w m)
  exact ⟨Sum.inr i,y,d i⟩

theorem Stage.pinned [Finite ι] (a : Stage f I (withinBands R W) F D A h)
    (r : Root D u (fun i => Tip.shadow f (A i)) Y U T) (z : Graph.Thin T)
    (hit : ∀ i, u ∈ Tip.shadow f (A i)) (ir : ∀ s, ¬ R s s)
    {f₀ : ℝ → Strip} (same : ∀ i, EqOn f f₀ (A i))
    (e : Graph.Thin (bad f₀ I R)) (m : D ∈ 𝓝 u) (J : Set ι) (p : 0 < δ) :
    ∃ O, closure O ⊆ D ∧ SmallSet O δ ∧
      ∃ G, Run O u (fun i => Tip.shadow f (A i)) Y J (links (Needed (withinBands R W) A)) U G ∧
      ∀ i, Overlap U (Tip.shadow f (A i)) u → G i = Homeomorph.refl Z := by
  obtain ⟨ρ,v,j⟩ := Metric.nhds_basis_closedBall.mem_iff.mp m
  have pos := lt_min v (half_pos p)
  let O := ball u (min ρ (δ / 2))
  have d : closure O ⊆ D :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_closedBall (min_le_left _ _)).trans j)
  refine ⟨O,d,(small_ball u p).mono (ball_subset_ball (min_le_right _ _)),?_⟩
  have r' : Root D u (fun i => Tip.shadow f (A i)) Y U (T ∪ bad f₀ I R) :=
    ⟨r.side,r.holds,fun i v => (r.edge i v).trans subset_union_left⟩
  obtain ⟨_,l,_⟩ := renew D (Needed (withinBands R W) A) _ a.spatial a.valid
  refine r'.pinned l a.spatial (a.sparse ?_) (thin_join z e) (mem_of_mem_nhds m)
    hit (fun _ _ p => Or.symm p) ?_ (toFinite J) (ball_mem_nhds _ pos)
  · intro i j s ms t mt r x es et
    rw [same i ms] at es
    rw [same j mt] at et
    exact Or.inr ⟨s,a.sub i ms,t,a.sub j mt,r.2.2,es,et⟩
  intro i p
  obtain ⟨s,v,_⟩ := hit i
  exact ir s ((a.necessary i i p s v s v).elim (fun x => x.2.2) (fun x => x.2.2))

def Profile.clamp (h : Profile ι) (φ : ℝ → ℝ) (cφ : Continuous φ) : Profile ι where
  gate i x := h.gate i (φ x)
  cont i := (h.cont i).comp cφ
  bound i _ := h.bound i _
  dis i j n _ := h.dis i j n _

end
end Tame.Clear

end
