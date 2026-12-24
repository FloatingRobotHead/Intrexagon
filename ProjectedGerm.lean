module
public import LocalCrossing
public import RelativeLift

@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {f : StandardDisk → X} {q : X → R3}
  {γ η : T → StandardDisk} {U : Set X}

structure ProjectedGerm (q : X → R3) (f : StandardDisk → X) (γ η : T → StandardDisk) where
  A : T × I → StandardDisk
  B : T × I → StandardDisk
  ca : Continuous A
  cb : Continuous B
  start : ∀ s, A (s,halfLevel) = γ s
  other : ∀ s, B (s,halfLevel) = η s
  k : T × I × I → R3
  ck : Continuous k
  hor : ∀ s u, k (s,u,halfLevel) = q (f (A (s,u)))
  vert : ∀ s v, k (s,halfLevel,v) = q (f (B (s,v)))
  loc : ∀ s, ∃ V ∈ 𝓝 (s,halfLevel,halfLevel), InjOn k V

end
end WeakSakuma
end
