import PhaseTwo.GroundFiltrationGood

/-! # Adding a stable direct summand to every stage in a finite chain -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [Infinite L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open GroundSection HeightKernel
variable {P Q T : Submodule K M} {μ : F.P}


theorem stable_sup (ht : V.CoeffStable T) (hq : V.CoeffStable Q) :
    V.CoeffStable (T ⊔ Q) := by
  intro u x h
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,ht u y hy,_,hq u z hz,rfl⟩

variable (π : M →ₗ[K] M) (ht : V.CoeffStable T) (hz : T ≤ LinearMap.ker π)
    (hq : ∀ x ∈ Q, π x = x)
include hz hq

omit [CharP K 2] in
theorem projects {x : M} (hx : x ∈ T ⊔ Q) : π x ∈ Q := by
  obtain ⟨y,hy,z,hy',rfl⟩ := Submodule.mem_sup.mp hx
  rwa [map_add,LinearMap.mem_ker.mp (hz hy),hq _ hy',zero_add]

include ht in
theorem projected_act (h : V.CoeffStable Q) {x : M} (hx : x ∈ T ⊔ Q)
    (u : G.frobeniusTwist.Dual) :
    π (V.action u x) = V.action u (π x) := by
  obtain ⟨y,hy,z,hy',rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,map_add,map_add,LinearMap.mem_ker.mp (hz (ht u _ hy)),
    LinearMap.mem_ker.mp (hz hy),hq _ (h u _ hy'),hq _ hy',zero_add,zero_add]

omit [CharP K 2] in
theorem projection_mem (hle : P ≤ Q) {x : M} (hx : x ∈ T ⊔ Q) :
    π x ∈ P ↔ x ∈ T ⊔ P := by
  constructor
  · obtain ⟨y,hy,z,hz',rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,LinearMap.mem_ker.mp (hz hy),hq _ hz',zero_add]
    exact fun hp => Submodule.mem_sup.mpr ⟨_,hy,_,hp,rfl⟩
  intro hp
  obtain ⟨y,hy,z,hz',rfl⟩ := Submodule.mem_sup.mp hp
  rwa [map_add,LinearMap.mem_ker.mp (hz hy),hq _ (hle hz'),zero_add]

include ht

def Factor.append (π : M →ₗ[K] M) (ht : V.CoeffStable T) (hz : T ≤ LinearMap.ker π)
    (hq : ∀ x ∈ Q, π x = x) (s : Factor d V P Q μ) : Factor d V (T ⊔ P) (T ⊔ Q) μ where
  le := sup_le_sup_left s.le _
  stable := stable_sup ht s.stable
  dominant := s.dominant
  q := s.q.comp ((π.comp (T ⊔ Q : Submodule K M).subtype).codRestrict Q
    fun x => projects π hz hq x.property)
  onto := by
    intro y
    obtain ⟨x,rfl⟩ := s.onto y
    refine ⟨⟨x.val,show x.val ∈ T ⊔ Q from (le_sup_right : Q ≤ T ⊔ Q) x.property⟩,?_⟩
    exact congrArg s.q (Subtype.ext (hq x.val x.property))
  ker x := (s.ker _).trans (projection_mem π hz hq s.le x.property)
  act u x := by
    let y := (⟨π x.val,projects π hz hq x.property⟩ : Q)
    refine Eq.trans ?_ (s.act u y)
    exact congrArg (fun z : Q => (s.q z).val)
      (Subtype.ext (projected_act π ht hz hq s.stable x.property u))

theorem Series.append (h : Series d V P Q) : Series d V (T ⊔ P) (T ⊔ Q) := by
  refine ABDegree.series_induction (C := fun U => (∀ x ∈ U, π x = x) →
    Series d V (T ⊔ P) (T ⊔ U)) h (fun _ => CharTwo.Chain.refl _) ?_ hq
  intro X Y _ ih hs hy
  apply (ih (fun x hx => hy x (hs.1 hx))).snoc
  refine ⟨sup_le_sup_left hs.1 _,stable_sup ht hs.2.1,?_⟩
  rcases hs.2.2 with he|⟨a,⟨s⟩⟩
  · rw [he]
    exact Or.inl rfl
  exact Or.inr ⟨a,⟨s.append π ht hz hy⟩⟩

end
end PhaseTwo.GroundFiltration
