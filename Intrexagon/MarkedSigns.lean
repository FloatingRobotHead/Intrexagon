module

public import Intrexagon.KeptTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {t a b c d i j k x z r : ℝ} {m : Mode} {f g : ℝ → Strip} {I P Q : Set ℝ} {δ : ℝ}
  {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ}
variable {duty : ℝ → Option Bool}

def atHeight (k : ℝ) (d : ℝ → Option Bool) (a : ℝ) :=
  if a = k then d else (fun _ => none)

def guardSet (f : ℝ → Strip) (I : Set ℝ) (V : Set ℝ) (d : ℝ → Option Bool) (s : Bool) :=
  planes V ∪ f '' (I \ interior {i | d i = some s})

def stopsAt (m : Mode) (f : ℝ → Strip) (I P Q V : Set ℝ) (k δ : ℝ)
    (d : ℝ → Option Bool) (s : Bool) :=
  signStops f m P Q (atHeight k d) (guardSet f I V d s) δ s

theorem guard_closed (v : Pieces f I P Q) (c : IsClosed V) (d : ℝ → Option Bool) (s : Bool) :
    IsClosed (guardSet f I V d s) :=
  (closed_planes c).union
    ((v.comp.diff isOpen_interior).image_of_continuousOn (v.cont.mono sdiff_subset)).isClosed

theorem guard_open (v : Pieces f I P Q) (n : k ∉ V) (mi : i ∈ I)
    (e : (f i).2.2 = k) (d : ∀ᶠ x in 𝓝 i, duty x = some s) :
    f i ∉ guardSet f I V duty s := by
  rintro (u|⟨j,⟨mj,w⟩,z⟩)
  · exact n (e ▸ (show (f i).2.2 ∈ V from u))
  obtain rfl := v.inj mj mi z
  exact w (mem_interior_iff_mem_nhds.mpr d)

theorem guard_stop (mi : i ∈ I) (a : duty i ≠ some s) :
    f i ∈ stopsAt m f I P Q V k δ duty s :=
  Or.inl (Or.inl (Or.inr ⟨i,⟨mi,fun t => a (interior_subset t)⟩,rfl⟩))

theorem GermSign.moves (u : GermSign f (bothTests f P Q) i s)
    (z : Ranks f I P Q) (mi : i ∈ I) (out : i ∉ closure P ∩ closure Q)
    (e : (f i).2.2 = k) (sg : Signed m k) (d : ∀ᶠ x in 𝓝 i, duty x = some s)
    (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ) :
    ¬ Obstacle (stopsAt m f I P Q V k δ duty) (events f (bothTests f P Q)) s (f i) := by
  apply u.free (duty := atHeight k duty) z.tk mi out (by rwa [e])
    (by simpa only [atHeight,e,↓reduceIte] using d) (guard_closed z.tk c duty s)
    (guard_open z.tk n mi e d) pos

theorem DirectedAt.moves (a : DirectedAt f P Q duty i j)
    (z : Ranks f I P Q) (mi : i ∈ P) (mj : j ∈ Q)
    (b : Objection f i j) (e : (f i).2.2 = k) (sg : Signed m k)
    (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ) :
    Drives (stopsAt m f I P Q V k δ duty) (events f (bothTests f P Q)) (f i) (f j) := by
  obtain ⟨s,u,v,h⟩ := a
  refine ⟨s,guard_stop (z.tk.first mi) u,guard_stop (z.tk.last mj) v,?_⟩
  rintro ⟨o,r⟩
  rcases h with ⟨d,g⟩|⟨d,g⟩
  · exact g.moves z (z.tk.first mi) (fun a => z.apart i mi a.2) e sg d c n pos o
  exact g.moves z (z.tk.last mj) (fun a => z.back j mj a.1) (b.on.trans e) sg d c n pos r

end
end Tame.Level

end
