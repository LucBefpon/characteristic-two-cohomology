import PhaseTwo.OrbitSymbols

/-!
# The reduced tangent cone is the paired orbit closure

The initial ideal is the kernel of the canonical map from functions on
the Lie algebra to the associated graded ring of the group closure at 1.
Its radical defines the paired cone in that very same Lie algebra.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.Symbol
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.TangentAndRees CharTwo.ExtensionA204.FaceAndDoubleRees
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem coord_domain (red : G.Reductive) (x : Null G) : IsDomain (Coord x.property) := by
  let := red.domain
  exact Function.Injective.isDomain _ (cone_model red.smooth x.property).inj

theorem group_domain (red : G.Reductive) (x : Null G) : IsDomain (GroupCoord red x) := by
  let := red.domain
  exact Function.Injective.isDomain _ (group_model red x).inj

theorem square_symbol_zero (red : G.Reductive) (x : Null G) (z : atOne G) :
    tangentQuot red x z ^ 2 = 0 ↔ quotient x.property (grAdicToCone red z) = 0 := by
  let := coord_domain red x
  obtain ⟨v,hv⟩ := ambient_square red z
  rw [← map_pow,← hv,tangent_commutes,map_eq_zero_iff _ (embed_inj red x),onLie_zero,
    ← ambient_eval red v,hv,map_pow,map_pow,pow_eq_zero_iff (by decide : 2 ≠ 0)]

def tangentMap (red : G.Reductive) (x : Null G) : tangent red x →ₐ[K] Coord x.property :=
  let f := (quotient x.property).comp (grAdicToCone red)
  let e := Ideal.quotientKerAlgEquivOfSurjective (tangentQuot_surjective red x)
  (Ideal.Quotient.liftₐ _ f fun z hz =>
    (square_symbol_zero red x z).mp (by
      rw [show tangentQuot red x z = 0 from hz,zero_pow (by decide : 2 ≠ 0)])).comp
        e.symm.toAlgHom

theorem tangentMap_quot (red : G.Reductive) (x : Null G) (z : atOne G) :
    tangentMap red x (tangentQuot red x z) = quotient x.property (grAdicToCone red z) := by
  rw [tangentMap,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,
    Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
  rfl

theorem tangentMap_surj (red : G.Reductive) (x : Null G) :
    Function.Surjective (tangentMap red x) := by
  intro b
  obtain ⟨f,rfl⟩ := quotient_surjective x.property b
  obtain ⟨z,rfl⟩ := grAdicToCone_surjective red f
  exact ⟨_,tangentMap_quot red x z⟩

theorem tangentMap_zero (red : G.Reductive) (x : Null G) (z : tangent red x) :
    tangentMap red x z = 0 ↔ z^2 = 0 := by
  obtain ⟨y,rfl⟩ := tangentQuot_surjective red x z
  rw [tangentMap_quot,square_symbol_zero]

theorem tangentMap_ker (red : G.Reductive) (x : Null G) :
    RingHom.ker (tangentMap red x) = nilradical (tangent red x) := by
  let := coord_domain red x
  ext z
  rw [RingHom.mem_ker,mem_nilradical]
  constructor
  · intro h
    exact ⟨2,(tangentMap_zero red x z).mp h⟩
  intro h
  exact (h.map (tangentMap red x)).eq_zero

def reducedTangent (red : G.Reductive) (x : Null G) :
    (tangent red x ⧸ nilradical (tangent red x)) ≃ₐ[K] Coord x.property :=
  (Ideal.quotientEquivAlgOfEq K (tangentMap_ker red x).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (tangentMap_surj red x))

theorem reducedTangent_mk (red : G.Reductive) (x : Null G) (z : tangent red x) :
    reducedTangent red x (Ideal.Quotient.mk _ z) = tangentMap red x z := by
  rw [reducedTangent,AlgEquiv.trans_apply,Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

def initialMap (G : AffineGroup K A) (I : Ideal G.Involutions) :
    G.Q →ₐ[K] Gr (adic (nZ I)) :=
  (gradedQuot (Ideal.Quotient.mkₐ K I) (Highest.involutionMaximal G)).comp
    (Highest.tangentConeMap G)

omit [IsAlgClosed K] in
theorem initialMap_surj (s : G.Smooth) (I : Ideal G.Involutions) :
    Function.Surjective (initialMap G I) :=
  (gradedQuot_surj (Highest.involutionMaximal G) (Ideal.Quotient.mkₐ_surjective K I)).comp
    (Highest.tangentConeMap_surjective G s)

theorem embedded (red : G.Reductive) (x : Null G) (p : G.Q) :
    tangentMap red x (initialMap G (groupIdeal red x) p) =
      quotient x.property (G.polyD.restrict p) := by
  change tangentMap red x (tangentQuot red x (Highest.tangentConeMap G p)) = _
  rw [tangentMap_quot,grAdicToCone_tangentConeMap]

theorem tangent_order (red : G.Reductive) (I : groupClosures red) :
    (RingHom.ker (initialMap G I.val).toRingHom).radical =
      (order red I).val.comap G.polyD.restrict.toRingHom := by
  obtain ⟨x,hx⟩ := (group_mem red).mp I.property
  rw [order_apply,← hx,psiIdeal_eq]
  ext p
  change (∃ n : ℕ, initialMap G (groupIdeal red x) (p^n) = 0) ↔
    G.polyD.restrict p ∈ orbitClosureIdeal G x.val x.property
  rw [← quotient_zero,← embedded]
  constructor
  · rintro ⟨n,hn⟩
    let := coord_domain red x
    apply IsNilpotent.eq_zero
    exact ⟨n,by rw [← map_pow,← map_pow,hn,map_zero]⟩
  intro h
  exact ⟨2,by rw [map_pow]; exact (tangentMap_zero red x _).mp h⟩

end
end PhaseTwo.Orbit
