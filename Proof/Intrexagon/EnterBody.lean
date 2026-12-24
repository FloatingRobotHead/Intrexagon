module

public import Intrexagon.HullTriangle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Section
noncomputable section

variable {a b c d p t i j L R h : ℝ} {J : Camera} {K : Knot} {m : Mode}
  {V U : Pt} {S : Set Pt}

theorem small_entry (h : Convex ℝ S) (m : U + V ∈ interior S)
    {P W : ℕ → Pt} {ε : ℕ → ℝ} (cp : Tendsto P atTop (𝓝 U))
    (cw : Tendsto W atTop (𝓝 V)) (ce : Tendsto ε atTop (𝓝 0))
    (mem : ∀ᶠ n in atTop, P n ∈ S) (pos : ∀ᶠ n in atTop, 0 < ε n) :
    ∀ᶠ n in atTop, P n + ε n • W n ∈ interior S := by
  filter_upwards [mem,pos,ce.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)),
    (cp.add cw).eventually (isOpen_interior.mem_nhds m)] with n q e f a
  have z := h.add_smul_sub_mem_interior q a (show ε n ∈ Ioc 0 1 from ⟨e,f.le⟩)
  rwa [add_sub_cancel_left] at z

theorem full_entry (B : OrdinaryFull J K p d b) (fb : front J K p b)
    (h : Convex ℝ S) (m : (interior S).Nonempty)
    (mem : ∀ᶠ u in 𝓝 b, proj J K p u ∈ S) :
    ∃ᶠ v in 𝓝 d, proj J K p v ∈ interior S := by
  obtain ⟨U,y⟩ := m
  obtain ⟨v,u,ε,W,cv,cu,ce,cw,r⟩ := B (U-proj J K p b)
  have g := small_entry h (by rwa [add_sub_cancel]) ((view_ct fb).tendsto.comp cu)
    cw ce (cu.eventually mem) (r.mono fun _ h => h.1)
  apply frequently_iff.mpr
  intro T t
  obtain ⟨n,⟨z,_,e⟩,w⟩ := ((g.and r).and (cv.eventually t)).exists
  exact ⟨v n,w,e.symm ▸ z⟩

theorem in_body (J : Camera) (K : Knot) (p : ℝ) (m : i ∈ Icc L R) :
    proj J K p i ∈ body J K p L R :=
  subset_convexHull ℝ _ (mem_image_of_mem _ m)

theorem Interlace.no_interior (r : Interlace J K p a b c d) (w : LineLaw J K p m) (no : ¬ Minor.HasCertificate K)
    (o : ¬ Distinguished J K p m (ordinate J K p c))
    (F : OrdinaryFull J K p a c) (B : OrdinaryFull J K p d b)
    (la : a ≤ L) (rc : R ≤ c) (mb : b ∈ Ioo L R)
    (above : ∀ i ∈ Icc L R, alt J K p d < alt J K p i) :
    ¬ (interior (body J K p L R)).Nonempty := by
  intro interior
  have e := full_entry B r.second.high (convex_convexHull ℝ _) interior
    ((eventually_mem_set.mpr (Icc_mem_nhds mb.1 mb.2)).mono fun _ => in_body _ _ _)
  have live (i) (m : i ∈ Icc L R) := r.live i (Icc_subset_Icc la (rc.trans r.order.kl.le) m)
  have h := r.first.exclusion F w no la (mb.1.trans mb.2) rc r.order.kl r.order.lp r.order.pi
    live r.second.low above (fun q => (o q).elim)
  obtain ⟨_,p,n⟩ := (e.and_eventually h).exists
  exact n p

theorem Interlace.axis (r : Interlace J K p a b c d) (w : LineLaw J K p m) (no : ¬ Minor.HasCertificate K)
    (o : ¬ Distinguished J K p m (ordinate J K p c))
    (F : OrdinaryFull J K p a c) (B : OrdinaryFull J K p d b) :
    ∃ V : Pt, V ≠ 0 ∧ ∀ᶠ i in 𝓝 b, det V (proj J K p i - proj J K p b) = 0 := by
  have m := ((alt_ct r.second.high).eventually (lt_mem_nhds r.second.lt)).and
    (eventually_mem_set.mpr (Ioo_mem_nhds r.order.ij r.order.jk))
  obtain ⟨l,u,⟨lb,bu⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp m
  obtain ⟨L,ll,lb'⟩ := exists_between lb
  obtain ⟨R,br,ru⟩ := exists_between bu
  have lt := lb'.trans br
  have h (i) (mi : i ∈ Icc L R) := sub (show i ∈ Ioo l u from
    ⟨ll.trans_le mi.1,mi.2.trans_lt ru⟩)
  have bad := r.no_interior w no o F B (h _ (left_mem_Icc.mpr lt.le)).2.1.le
    (h _ (right_mem_Icc.mpr lt.le)).2.2.le ⟨lb',br⟩ (fun _ y => (h _ y).1)
  have near := eventually_mem_set.mpr (Icc_mem_nhds lb' br)
  obtain ⟨j,x,mj⟩ := ((Split.other w.split r.second.high (proj J K p b)).and_eventually
    near).exists
  refine ⟨_,sub_ne_zero.mpr x,near.mono fun _ e => ?_⟩
  exact Section.collinear (convex_convexHull ℝ _) bad (in_body _ _ _ near.self_of_nhds)
    (in_body _ _ _ mj) (in_body _ _ _ e)

end
end Tame.Level

end
