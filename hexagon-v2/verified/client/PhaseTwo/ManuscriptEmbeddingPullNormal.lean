import PhaseTwo.ManuscriptEmbeddingPull

/-!
# Normality of the pullback subalgebra
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}
    {L : Type} [Field L] [Algebra R E] [Algebra S L] {q : R →ₐ[K] S}
    {x x' : E} {y y' : L}

variable [Algebra K E] [Algebra K L] [IsScalarTower K R E] [IsScalarTower K S L]
    [IsDomain S] {T : Subalgebra K L}

variable [IsDomain R] [IsFractionRing R E] [IsFractionRing S L]

omit [IsDomain R] in
theorem pull_stalk (q : R →ₐ[K] S) :
    ∃ I, Stalk (RingHom.ker q.toRingHom) (pull q E (⊤ : Subalgebra K L)) I := by
  let U := pull q E (⊤ : Subalgebra K L)
  let P := RingHom.ker q.toRingHom
  let hp : P.IsPrime := RingHom.ker_isPrime q.toRingHom
  let i : R →+* U := (algebraMap R E).codRestrict U
    (fun a => ⟨_,trivial,residue_base q a⟩)
  let := i.toAlgebra
  let : IsScalarTower R U E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have loc : IsLocalization.AtPrime U P := by
    apply (isLocalization_iff P.primeCompl U).mpr
    refine ⟨fun b => ?_,fun z => ?_,fun {a b} h => ?_⟩
    · have hb : q b.val ≠ 0 := b.property
      have hb' : (b : R) ≠ 0 := fun h => hb ((congrArg q h).trans (map_zero q))
      have hi := (residue_base (E := E) (L := L) q b).inv (mt IsFractionRing.to_map_eq_zero_iff.mp hb)
      exact IsUnit.of_mul_eq_one (⟨(algebraMap R E b)⁻¹,_,trivial,hi⟩ : U)
        (Subtype.ext (mul_inv_cancel₀ (mt IsFractionRing.to_map_eq_zero_iff.mp hb')))
    · obtain ⟨_,_,a,b,hb,he,_⟩ := z.property
      exact ⟨⟨a,b,hb⟩,Subtype.ext he⟩
    · have he : a = b := IsFractionRing.injective R E (congrArg Subtype.val h)
      exact ⟨1,by rw [he]⟩
  let hl : IsLocalRing U := IsLocalization.AtPrime.isLocalRing U P
  exact ⟨IsLocalRing.maximalIdeal U,hp,inferInstance,inferInstance,loc,hl,rfl⟩

variable [IsIntegrallyClosed R]

theorem pull_normal (q : R →ₐ[K] S) (hn : ∀ y : L, IsIntegral T y → y ∈ T)
    (x : E) (hx : IsIntegral (pull q E T) x) : x ∈ pull q E T := by
  let U := pull q E (⊤ : Subalgebra K L)
  let V := pull q E T
  let i : V →ₐ[K] U := Subalgebra.inclusion (pull_top q T)
  let _ := i.toAlgebra
  let _ : IsScalarTower V U E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨I,hs⟩ := pull_stalk (L := L) (E := E) q
  have hx' : x ∈ U := hs.normal x (IsIntegral.tower_top (A := U) hx)
  let a : U := ⟨x,hx'⟩
  have ha : IsIntegral V a := (isIntegral_algHom_iff (IsScalarTower.toAlgHom V U E)
    Subtype.val_injective).mp hx
  let r : U →+* L := (algebraMap (⊤ : Subalgebra K L) L).comp
    (specialize q E (⊤ : Subalgebra K L)).toRingHom
  let u : V →+* T := (specialize q E T).toRingHom
  have he : (algebraMap T L).comp u = r.comp (algebraMap V U) :=
    RingHom.ext fun z => (specialize_spec z).unique (specialize_spec (i z))
  exact (pull_iff (specialize_spec a)).mpr (hn (r a) (IsIntegral.map_of_comp_eq u r he ha))

end
end PhaseTwo.ManuscriptEmbedding
