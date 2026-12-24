module

public import Intrexagon.SoloReserve
public import Intrexagon.JointExhaust

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {D B V : Set ℝ} {F : Set Strip} {δ ε : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z} {H : Set Z}

theorem solo_available {P Q X : Set ℝ} {T : Set Z}
    (a : Clear.Solo f (Icc L R) P Q B z (f b).2 H T) (cl : IsClosed B)
    (dis : Disjoint P Q) (lr : L < R) (cont : ContinuousOn f (Icc L R)) (inj : InjOn f (Icc L R))
    (small : Graph.Thin (bad f (Icc L R) (adverse f P Q)))
    (pin : b ∈ X) (st : ∀ i ∈ X, i ∈ Icc L R ∧ i ∉ P ∧ (f i).2 = (f b).2)
    (φ : ℝ → ℝ) (cφ : Continuous φ) (agrees : ∀ i ∈ Icc L R, φ (f i).1 = (f i).1)
    (outside : ∀ y ∉ F, φ y.1 = y.1) (base : ∀ y ∈ F, φ y.1 = (f b).1) :
    ReservedAt f (Icc L R) P Q b X F B := by
  have uniform : UniformAt f (Icc L R) (withinBands (adverse f P Q) P) (f b).2 :=
    fun _ _ _ _ => Or.inl (Eventually.of_forall fun _ w => disjoint_left.mp dis w.1 w.2.2.1)
  intro M G D e kept
  refine reserve_bands uniform lr cont inj small a.side a.sparse cl
    {x ∈ P | (f x).1 < z} (sep_subset _ _) ?_ ?_ pin st φ cφ agrees outside base e kept
  · intro x m b
    exact (a.edge x m b).mono fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  intro x m
  right; left
  filter_upwards [a.core x m] with y k w h t
  rcases t with t|t
  · exact (disjoint_left.mp dis h.1 t.1).elim
  exact k (t.2.2.trans h.2) t.1

theorem solo_repair {P Q X : Set ℝ} (tk : Pieces f (Icc L R) P Q)
    (weak : WeakErrors f (Icc L R) P Q) (thin : ∀ x, Thin f (Icc L R) x)
    (sub : b ∈ X ∧ X ⊆ Icc L R) (p : 0 < δ)
    (core : ∀ {i j}, i ∈ P → j ∈ Q → (f j).1 < (f i).1 → i ∈ Ioo l r)
    (w : ∀ i ∈ Ioo l r, (f i).2 = (f b).2 →
      ∀ j ∈ Q, (f j).2 = (f b).2 → (f j).1 < (f i).1 →
      ∃ V ∈ 𝓝 i, ReservedAt f (Icc L R) (Ioo l r) Q b X F V) :
    ∃ M, Repair f (Icc L R) P Q b δ M ∧ EqOn M id F ∧ (∀ i ∈ X, M (f i) = f i) ∧
      RigidPairs f (Icc L R) (adverse f P Q) M := by
  let B := {i ∈ Ioo l r | ∃ j ∈ Q, (f j).2 = (f b).2 ∧ (f j).1 < (f i).1}
  have ok : ReservedCover f (Icc L R) (Ioo l r) Q b X F B := by
    rintro i ⟨mi,j,mj,e,h⟩ v
    exact w i mi v.2 j mj e h
  obtain ⟨M,g,fixed,_⟩ := reserved_clear_exhaustion tk.cont thin sub (wall_closed _ _)
    (wall_free (f b).2 p).free ok
  have full : Exhausted f (Icc L R) P Q b (wall (f b).2 δ) B M :=
    ⟨g.approx,g.height,fun _ y => g.fixed (.inl y),g.thin,g.center,g.fiber,
      fun _ mi _ mj e => g.kept _ mi _ mj ⟨e.1,core e.2.1 e.1 e.2.2,e.2.2⟩⟩
  obtain ⟨rp,k⟩ := full.repair tk weak (fun _ mi j mj lt e => ⟨core mi mj lt,j,mj,e,lt⟩)
  exact ⟨M,rp,fun _ y => g.fixed (.inr y),fixed,k⟩

theorem MiddleData.solo_low (h : MiddleData J K p L l t r R f)
    (q : (f r).2 = (f l).2)
    (w : ∀ i ∈ Ioo l r, (f i).2 = (f l).2 →
      (∃ j ∈ Icc L l ∪ Icc r R, (f j).2 = (f l).2 ∧ (f j).1 < (f i).1) →
      ∃ V ∈ 𝓝 i, ReservedAt f (Icc L R) (Ioo l r) (wings L l r R) l {l,r} ∅ V) :
    OpenLow f L l r R := by
  have sub : ({l,r} : Set ℝ) ⊆ Icc L R :=
    insert_subset h.frame.cuts.1 (singleton_subset_iff.mpr h.frame.cuts.2)
  apply OpenLow.seq
  intro ε a
  obtain ⟨δ,p,z⟩ := exists_between (half_pos a)
  obtain ⟨M,g,_,fixed,_⟩ := solo_repair (F := ∅) (b:=l) (l:=l) (r:=r) (X:={l,r})
    h.frame.pieces h.weak h.frame.thin ⟨Or.inl rfl,sub⟩ p (fun mi _ _ => mi)
    (fun i mi y j mj e lt => w i mi y ⟨j,mj.imp (fun a => Ico_subset_Icc_self a)
      (fun a => Ioc_subset_Icc_self a),e,lt⟩)
  refine ⟨M,g.approx,fun x => (wall_small g.fixed g.height p x).trans
    (show δ+δ < ε by linarith),(h.frame.moved g.thin).framed g.frame g.clear ?_⟩
  have e : ((M ∘ f) r).2 = ((M ∘ f) l).2 := by
    simp only [Function.comp_apply,fixed r (Or.inr rfl),fixed l (Or.inl rfl),q]
  rw [e]
  exact g.clear

end
end Tame.Level

end
