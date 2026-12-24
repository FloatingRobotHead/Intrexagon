module
public import TriplePair

@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower Module Topology Filter
noncomputable section
variable {V : Type} [Fintype V] {v : V → R3} {K : Tower.Complex V}
    {S T : Finset V} {x : (V → ℝ) × (V → ℝ)}

theorem motion_combine (v : V → R3) (x y : V → ℝ) (r : ℝ) :
    combine v (x + r • y) = combine v x + r • combine v y := by
  simpa only [one_smul] using mix_combine v 1 r x y

theorem near_core {u z : V → ℝ} {U : Set ℝ} (pre : present K S) (hz : z ∈ K.core S)
    (sub : supported S u) (mass : ∑ i, u i = 0)
    (sign : ∀ i ∈ S, z i = 0 → ∀ t ∈ U, 0 ≤ t * u i) :
    ∀ᶠ t : ℝ in 𝓝[U] 0, z + t • u ∈ K.core S := by
  have ge : ∀ᶠ t : ℝ in 𝓝[U] 0, ∀ i, 0 ≤ z i + t * u i := by
    apply eventually_all.mpr
    intro i
    by_cases h : z i = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h,zero_add]
      by_cases hi : i ∈ S
      · exact sign i hi h t ht
      simp [sub i hi]
    have c : Continuous (fun t : ℝ => z i + t * u i) := by fun_prop
    have p := lt_of_le_of_ne (K.nonneg _ hz.1 i) (Ne.symm h)
    exact (c.continuousWithinAt.eventually (lt_mem_nhds (by simpa using p))).mono fun _ ht => ht.le
  obtain ⟨w,hw,full⟩ := pre
  apply ge.mono
  intro t ht
  have off : supported S (z + t • u) := fun i hi => by simp [hz.2 i hi,sub i hi]
  refine ⟨K.face _ hw _ ht ?_ (fun i hi => off i (fun mem => full i mem hi)),off⟩
  simp [Finset.sum_add_distrib,← Finset.mul_sum,mass,K.total z hz.1]

theorem grow (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    {i : V} (hi : i ∈ S) (l : ∀ j ∈ S, j ≠ i → x.1 j ≠ 0) (r : ∀ j ∈ T, x.2 j ≠ 0) :
    ∃ y ∈ facePair K v S T, x.1 i < y.1 i := by
  classical
  let extend (A : Finset V) : (↥A → ℝ) →ₗ[ℝ] (V → ℝ) :=
    LinearMap.pi fun i => if h : i ∈ A then LinearMap.proj (⟨i,h⟩ : ↥A) else 0
  have sub (A : Finset V) (u : ↥A → ℝ) : supported A (extend A u) :=
    fun i hi => by simp [extend,hi]
  have retract (A : Finset V) (u : ↥A → ℝ) (zero : extend A u = 0) : u = 0 := by
    funext i
    simpa [extend,i.property] using congrFun zero i.val
  let M : ((↥S → ℝ) × (↥T → ℝ)) →ₗ[ℝ] R3 × ℝ × ℝ := {
    toFun := fun u => (combine v (extend S u.1) - combine v (extend T u.2),
      ∑ i, extend S u.1 i, ∑ i, extend T u.2 i)
    map_add' := by
      intro a b
      simp [combine,add_smul,Finset.sum_add_distrib,add_sub_add_comm]
    map_smul' := by
      intro a b
      simp [combine,mul_smul,Finset.smul_sum,Finset.mul_sum,smul_sub] }
  obtain ⟨d,hd,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M) (by norm_num [finrank_prod,finrank_pi,R3,hs,ht]))
  obtain ⟨u,hu,nu,sg⟩ : ∃ u ∈ LinearMap.ker M, u ≠ 0 ∧ 0 ≤ u.1 ⟨i,hi⟩ := by
    rcases le_total 0 (d.1 ⟨i,hi⟩) with h|h
    · exact ⟨d,hd,ne,h⟩
    exact ⟨-d,(LinearMap.ker M).neg_mem hd,neg_ne_zero.mpr ne,neg_nonneg.mpr h⟩
  let w : (V → ℝ) × (V → ℝ) := (extend S u.1,extend T u.2)
  have nw : w ≠ 0 := fun e =>
    nu (Prod.ext (retract S _ (congrArg Prod.fst e)) (retract T _ (congrArg Prod.snd e)))
  have p : 0 ≤ w.1 i := by simpa [w,extend,hi] using sg
  have e := LinearMap.mem_ker.mp hu
  have a := near_core (U := Ioi 0) ok.1 hx.1 (sub S u.1) (congrArg (fun x => x.2.1) e)
    (fun j hj z t ht => mul_nonneg (le_of_lt ht)
      ((show i = j from Eq.symm (by_contra fun ne => l j hj ne z)) ▸ p))
  have b := near_core (U := Ioi 0) ok.2.1 hx.2.1 (sub T u.2) (congrArg (fun x => x.2.2) e)
    (fun j hj z => (r j hj z).elim)
  obtain ⟨t,pos,h₁,h₂⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (a.and b)).exists
  have mem : x + t • w ∈ facePair K v S T := by
    refine ⟨h₁,h₂,?_⟩
    have move : combine v w.1 = combine v w.2 := sub_eq_zero.mp (congrArg Prod.fst e)
    change combine v (x.1 + t • w.1) = combine v (x.2 + t • w.2)
    rw [motion_combine,motion_combine,hx.2.2,move]
  refine ⟨_,mem,lt_of_le_of_ne (le_add_of_nonneg_right (mul_nonneg pos.le p)) ?_⟩
  intro eq
  exact (smul_ne_zero pos.ne' nw) (add_eq_left.mp (pair_eq gen ok hs ht hi hx mem eq).symm)

end
end WeakSakuma.Position
end
