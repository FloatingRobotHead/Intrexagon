module

public import Intrexagon.ProtectedMotion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def StillAway (J : Camera) (K : Knot) (p : ℝ) (m : Mode)
    (f : ℝ → Strip) (I : Set ℝ) (δ : ℝ) (M : Strip ≃ₜ Strip) :=
  m = .plane → ∀ i ∈ I, δ < |ordinate J K p i| → (M : Strip → Strip) =ᶠ[𝓝 (f i)] id

def stillSet (δ : ℝ) (m : Mode) : Set Strip := {x | m = .plane ∧ δ ≤ |x.2.2|}

theorem still_closed (δ : ℝ) (m : Mode) : IsClosed (stillSet δ m) :=
  isClosed_const.inter (isClosed_le continuous_const continuous_snd.snd.abs)

def ClearsSigned (J : Camera) (K : Knot) (p : ℝ) (m : Mode)
    (f : ℝ → Strip) (I P Q : Set ℝ) (F : Set Strip) :=
  ∀ δ > 0, ∃ M, Cleared M f I P Q {y | Signed m y} F δ ∧ Protects J K p m P Q M f ∧
    StillAway J K p m f I δ M

def FreeSigned (J : Camera) (K : Knot) (p : ℝ) (m : Mode)
    (f : ℝ → Strip) (P Q : Set ℝ) (F : Set Strip) :=
  ∀ i ∈ P, ∀ j ∈ Q, Bond J K p j i → Signed m (ordinate J K p i) → f i ∉ F ∧ f j ∉ F

variable {a b c d p t i j δ L R A C : ℝ} {J : Camera} {K : Knot} {m : Mode} {D Q P I : Set ℝ}
  {f : ℝ → Strip} {F : Set Strip} {M : Strip ≃ₜ Strip}

theorem still_off (u : LowerBy (Chord.image J K p) f I) (mi : i ∈ I)
    (pos : 0 < δ) (y : Signed m (ordinate J K p i)) : f i ∉ stillSet δ m := by
  rintro ⟨rfl,h⟩
  rw [u.fixed mi] at h
  change δ ≤ |ordinate J K p i| at h
  rw [signed_plane y,abs_zero] at h
  exact pos.not_ge h

theorem still_yields (u : LowerBy (Chord.image J K p) f I)
    (fix : EqOn M id (stillSet δ m)) : StillAway J K p m f I δ M := by
  intro e i mi y
  have a : δ < |(f i).2.2| := by rw [u.fixed mi]; exact y
  have c : Continuous (fun x : Strip => |x.2.2|) := continuous_snd.snd.abs
  filter_upwards [(c.tendsto (f i)).eventually (lt_mem_nhds a)] with x hx
  exact fix ⟨e,le_of_lt hx⟩

theorem ClearsSigned.line (h : ClearsSigned J K p .straight f I P Q F) (pos : 0 < δ) :
    ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧ EqOn M id F ∧
      WholeBefore (M ∘ f) P Q ∧
      (∀ L R, Icc L R ⊆ I → (∀ u, Thin f (Icc L R) u) →
        ∀ u, Thin (M ∘ f) (Icc L R) u) := by
  obtain ⟨M,g,_⟩ := h δ pos
  exact ⟨M,g.appr,g.short,g.fixed,g.order (fun _ _ => Or.inr rfl),g.thin⟩

theorem CutSetup.clears (h : CutSetup J K p L t R b d m D I P Q f)
    (cf : IsClosed F) (out : FreeSigned J K p m f P Q F) :
    ClearsSigned J K p m f I P Q F := by
  intro δ pos
  have free : FreeSigned J K p m f P Q (F ∪ stillSet δ m) := by
    intro i mi j mj z y
    have a := out _ mi _ mj z y
    refine ⟨not_or.mpr ⟨a.1,still_off h.lower (h.tk.first mi) pos y⟩,not_or.mpr ⟨a.2,?_⟩⟩
    exact still_off h.lower (h.tk.last mj) pos (by rwa [z.on])
  obtain ⟨M,g,t⟩ := h.protected_motion (cf.union (still_closed δ m)) pos
    (fun _ h0 => by
      obtain ⟨⟨mi,j,mj,lt,e⟩,sg⟩ := h0
      exact (free _ mi _ mj ⟨h.low (subset_closure mj),h.high mi,e.symm,lt⟩ sg).1)
    (fun _ mj _ mi y z => (free _ mi _ mj z y).2)
  exact ⟨M,{g with fixed := g.fixed.mono subset_union_left},t,
    still_yields h.lower (g.fixed.mono subset_union_right)⟩

theorem TerminalB.interval (B : TerminalB J K p m (Icc A C) b d)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ A) (ab : A ≤ b) (dc : d ≤ C) (cr : C ≤ R)
    (u : LowerBy (Chord.image J K p) f (Icc A C)) :
    CutSetup J K p L t R b d m (Icc A C) (Icc A C) (Ioc b C) (Ico A b) f := by
  have tk := r.track v.reg.v
  have inc := Icc_subset_Icc la cr
  refine ⟨B,r,v,la.trans ab,dc.trans cr,?_,fun _ h => h.2,?_,?_,?_,
    ⟨isCompact_Icc,tk.cont.mono inc,tk.inj.mono inc,?_,?_⟩,u⟩
  · intro x mx
    have e : x ∈ Icc A b := closure_minimal Ico_subset_Icc_self isClosed_Icc mx
    exact ⟨⟨e.1,e.2.trans (B.lt.le.trans dc)⟩,la.trans e.1,e.2⟩
  · intro i mi
    exact ⟨⟨ab.trans mi.1.le,mi.2⟩,mi.1,mi.2.trans cr⟩
  · intro i mi
    have e : i ∈ Icc b C := closure_minimal Ioc_subset_Icc_self isClosed_Icc mi
    exact e.1.lt_or_eq.elim (fun l => Or.inl ⟨l,e.2⟩) (fun z => Or.inr z.symm)
  · exact fun _ mi => Icc_subset_Icc (ab.trans B.lt.le) mi.2
  · exact fun _ mi => ⟨ab.trans mi.1.le,mi.2⟩
  exact fun _ mj => ⟨mj.1,mj.2.le.trans (B.lt.le.trans dc)⟩

theorem TerminalB.open_cut (B : TerminalB J K p m (Icc A C) b d)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ A) (ab : A ≤ b) (dc : d ≤ C) (cr : C ≤ R)
    (u : LowerBy (Chord.image J K p) f (Icc A C))
    (cf : IsClosed F) (out : FreeSigned J K p m f (Ioc b C) (Ico A b) F) :
    ClearsSigned J K p m f (Icc A C) (Ioc b C) (Ico A b) F :=
  (B.interval r v la ab dc cr u).clears cf out

end
end Tame.Level

end
