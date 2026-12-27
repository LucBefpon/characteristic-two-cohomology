import PhaseTwo.OrbitFieldGradedLocalAscend

/-! # Consequences that descend along injections of the two full algebras -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

structure Profile (R S : Type) [CommRing R] [CommRing S] (P : Set R) : Prop where
  domain : IsDomain S
  irreducible : (nilradical R).IsPrime
  nil : ∀ x : R, IsNilpotent x ↔ x ^ 2 = 0
  linear : ∀ x ∈ P, IsNilpotent x → x = 0

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    {P : Set R} {Q : Set T}

theorem Profile.pull (h : Profile T U Q) {i : R →+* T} {j : S →+* U}
    (hi : Function.Injective i) (hj : Function.Injective j) (hq : ∀ x ∈ P, i x ∈ Q) :
    Profile R S P := by
  have := h.domain
  refine ⟨hj.isDomain j,?_,?_,?_⟩
  · have he : nilradical R = (nilradical T).comap i := by
      ext x
      rw [Ideal.mem_comap,mem_nilradical,mem_nilradical]
      refine ⟨fun hx => hx.map i,?_⟩
      rintro ⟨n,hn⟩
      exact ⟨n,hi (by rw [map_pow,hn,map_zero])⟩
    rw [he]
    have := h.irreducible
    exact Ideal.IsPrime.comap i
  · intro x
    refine ⟨fun hx => hi ?_,fun hx => ⟨2,hx⟩⟩
    rw [map_pow,map_zero]
    exact (h.nil _).mp (hx.map i)
  intro x hx hn
  exact hi ((h.linear _ (hq x hx) (hn.map i)).trans (map_zero i).symm)

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}
    {u : L ⊗[K] Tangent m →ₐ[L] L ⊗[K] Tangent n}

theorem Comparison.profile (h : Comparison u) [IsDomain (L ⊗[K] Tangent n)] :
    Profile (L ⊗[K] Tangent m) (L ⊗[K] Tangent n) (part K L m 1) := by
  refine ⟨inferInstance,?_,h.nil_iff,?_⟩
  · rw [h.radical]
    exact RingHom.ker_isPrime _
  intro x hx hn
  exact h.linear hx (Submodule.zero_mem _) ((IsReduced.eq_zero _ (hn.map u)).trans (map_zero u).symm)

variable {E : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]

theorem profile_down (h : Profile (L ⊗[K] Tangent m) (L ⊗[K] Tangent n) (part K L m 1)) :
    Profile (E ⊗[K] Tangent m) (E ⊗[K] Tangent n) (part K E m 1) :=
  h.pull up_extends.injective up_extends.injective (fun x hx => (up_part 1 x).mpr hx)

theorem profile_ground (h : Profile (L ⊗[K] Tangent m) (L ⊗[K] Tangent n) (part K L m 1)) :
    Profile (Tangent m) (Tangent n) (piece K m 1) :=
  h.pull (Scalar.Extends.original K L _).injective (Scalar.Extends.original K L _).injective
    (fun _ hx => Submodule.tmul_mem_baseChange_of_mem _ hx)

end
end PhaseTwo.OrbitFieldGradedLocal
