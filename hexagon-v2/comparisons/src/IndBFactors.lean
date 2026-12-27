import IndBComparison

/-!
Comparison on the actual linear quotient of successive stages. The
geometric side refers only to the action, the quotient and sections of
the associated line. An equivalence is required over every test ring
with the same maps under restriction and specialization.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

section
variable {K M N : Type} [CommRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (i : N →ₗ[K] M)

def quotientEquiv {P : Type} [AddCommGroup P] [Module K P] (p : M →ₗ[K] P)
    (he : Function.Exact i p) (hs : Function.Surjective p) :
    (M ⧸ i.range) ≃ₗ[K] P :=
  (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp he).symm).trans
    (p.quotKerEquivOfSurjective hs)

theorem quotientEquiv_mk {P : Type} [AddCommGroup P] [Module K P] (p : M →ₗ[K] P)
    (he : Function.Exact i p) (hs : Function.Surjective p) (x : M) :
    quotientEquiv i p he hs (i.range.mkQ x) = p x := by
  change quotientEquiv i p he hs (Submodule.Quotient.mk x) = p x
  rw [quotientEquiv,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end

variable {K A M N : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (i : N →ₗ[K] M)
  {G : AffineGroup K A} {F : G.Flag} [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
  (d : F.Data) (red : G.Reductive) (a : F.P) (V : G.Representation M)
local notation "sep" => G.separating_of_smooth red.smooth

theorem ground_action (u : G.Point K) (x : d.nabla a) :
    ground d red a ((d.costandard red a).onPoints u x) =
      act d red a K u (ground d red a x) := by
  have h := equivariant d red a (base K u) ((1 : K) ⊗ₜ[K] x)
  rw [Representation.onTest_base] at h
  exact h

/-- Specification of a literal quotient by a map of stages, with
equivariance on representatives and a single compatible family of
identifications. Neither a quotient map into nabla nor its existence
occurs in this specification. -/
structure Factor (d : F.Data) (red : G.Reductive) (a : F.P)
    (i : N →ₗ[K] M) (V : G.Representation M) where
  iso : (M ⧸ i.range) ≃ₗ[K] Sections d red a K
  action : ∀ (u : G.Point K) (x : M),
    iso (i.range.mkQ (V.onPoints u x)) = act d red a K u (iso (i.range.mkQ x))
  test : ∀ (R : Type) [CommRing R] [Algebra K R],
    ((R ⊗[K] M) ⧸ (i.baseChange R).range) ≃ₗ[R] Sections d red a R
  equiv : ∀ (R : Type) [CommRing R] [Algebra K R] (u : G.Point R) (x : R ⊗[K] M),
    test R ((i.baseChange R).range.mkQ (V.onTest R u x)) =
      act d red a R u (test R ((i.baseChange R).range.mkQ x))
  restrict : ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (f : R →ₐ[K] S) (x : R ⊗[K] M),
    (test R ((i.baseChange R).range.mkQ x)).restrict f =
      test S ((i.baseChange S).range.mkQ (TensorProduct.map f.toLinearMap LinearMap.id x))
  specialize : ∀ (R : Type) [CommRing R] [Algebra K R] (x : M),
    (iso (i.range.mkQ x)).restrict (Algebra.ofId K R) =
      test R ((i.baseChange R).range.mkQ ((1 : R) ⊗ₜ[K] x))

/-- Use the release factor map without any choice of basis or splitting. -/
def toFactor (p : M →ₗ[K] d.nabla a) (he : Function.Exact i p)
    (hs : Function.Surjective p) (hp : V.Intertwines (d.costandard red a) p) :
    Factor d red a i V where
  iso := (quotientEquiv i p he hs).trans (ground d red a)
  action u x := by
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,quotientEquiv_mk,quotientEquiv_mk,
      ←(Representation.intertwines_points sep _ _ _).mp hp,ground_action]
  test R _ _ := (quotientEquiv (i.baseChange R) (p.baseChange R)
    (Representation.exact_test R he hs) (LinearMap.baseChange_surjective R hs)).trans
      (over d red a R)
  equiv R _ _ u x := by
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,quotientEquiv_mk,quotientEquiv_mk,
      ←(Representation.intertwines_test _ _ _).mp hp,equivariant]
  restrict := by
    intro R S _ _ _ _ f x
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,quotientEquiv_mk,quotientEquiv_mk,
      over_natural]
    apply congrArg (over d red a S)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul r x => rw [LinearMap.baseChange_tmul,TensorProduct.map_tmul,
        TensorProduct.map_tmul,LinearMap.id_apply,LinearMap.id_apply,LinearMap.baseChange_tmul]
  specialize R _ _ x := by
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,quotientEquiv_mk,quotientEquiv_mk,
      LinearMap.baseChange_tmul,extend_ground]

/-- Extract the actual map back from a section quotient. -/
def ofFactor (e : Factor d red a i V) : M →ₗ[K] d.nabla a :=
  (ground d red a).symm.toLinearMap.comp (e.iso.toLinearMap.comp i.range.mkQ)

theorem ofFactor_exact (e : Factor d red a i V) : Function.Exact i (ofFactor i d red a V e) := by
  intro x
  change (ground d red a).symm (e.iso (i.range.mkQ x)) = 0 ↔ _
  rw [map_eq_zero_iff _ (ground d red a).symm.injective,map_eq_zero_iff _ e.iso.injective]
  exact Submodule.Quotient.mk_eq_zero i.range

theorem ofFactor_surjective (e : Factor d red a i V) :
    Function.Surjective (ofFactor i d red a V e) :=
  (ground d red a).symm.surjective.comp (e.iso.surjective.comp i.range.mkQ_surjective)

theorem ofFactor_intertwines (e : Factor d red a i V) :
    V.Intertwines (d.costandard red a) (ofFactor i d red a V e) := by
  apply (Representation.intertwines_points sep _ _ _).mpr
  intro u x
  apply (ground d red a).injective
  change ground d red a ((d.costandard red a).onPoints u
      ((ground d red a).symm (e.iso (i.range.mkQ x)))) =
    ground d red a ((ground d red a).symm (e.iso (i.range.mkQ (V.onPoints u x))))
  rw [ground_action,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,e.action]

theorem factor_iff :
    Nonempty (Factor d red a i V) ↔
      ∃ p : M →ₗ[K] d.nabla a, Function.Surjective p ∧ Function.Exact i p ∧
        V.Intertwines (d.costandard red a) p := by
  constructor
  · rintro ⟨e⟩
    exact ⟨_,ofFactor_surjective i d red a V e,ofFactor_exact i d red a V e,
      ofFactor_intertwines i d red a V e⟩
  rintro ⟨p,hs,he,hp⟩
  exact ⟨toFactor i d red a V p he hs hp⟩


theorem ofFactor_toFactor (p : M →ₗ[K] d.nabla a) (he : Function.Exact i p)
    (hs : Function.Surjective p) (hp : V.Intertwines (d.costandard red a) p) :
    ofFactor i d red a V (toFactor i d red a V p he hs hp) = p := by
  apply LinearMap.ext
  intro x
  change (ground d red a).symm
    (ground d red a (quotientEquiv i p he hs (i.range.mkQ x))) = _
  rw [LinearEquiv.symm_apply_apply,quotientEquiv_mk]

/-- The extracted map recovers the very identification over any test,
not just an abstract module in the same isomorphism class. -/
theorem recover_test (e : Factor d red a i V) (R : Type) [CommRing R] [Algebra K R]
    (x : R ⊗[K] M) :
    over d red a R ((ofFactor i d red a V e).baseChange R x) =
      e.test R ((i.baseChange R).range.mkQ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul r x =>
    have ht : (r ⊗ₜ[K] x) = r • ((1 : R) ⊗ₜ[K] x) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [ht,map_smul,map_smul,map_smul,map_smul,LinearMap.baseChange_tmul,
      ←extend_ground,←e.specialize]
    change r • (ground d red a ((ground d red a).symm (e.iso (i.range.mkQ x)))).restrict _ = _
    rw [LinearEquiv.apply_symm_apply]

theorem toFactor_ofFactor (e : Factor d red a i V) :
    toFactor i d red a V _ (ofFactor_exact i d red a V e)
      (ofFactor_surjective i d red a V e) (ofFactor_intertwines i d red a V e) = e := by
  let e' := toFactor i d red a V _ (ofFactor_exact i d red a V e)
    (ofFactor_surjective i d red a V e) (ofFactor_intertwines i d red a V e)
  have h₀ : e'.iso = e.iso := by
    apply LinearEquiv.ext
    intro z
    obtain ⟨x,rfl⟩ := i.range.mkQ_surjective z
    unfold e' toFactor
    rw [LinearEquiv.trans_apply,quotientEquiv_mk]
    exact (ground d red a).apply_symm_apply _
  have hR : e'.test = e.test := by
    funext R _ _
    apply LinearEquiv.ext
    intro z
    obtain ⟨x,rfl⟩ := (i.baseChange R).range.mkQ_surjective z
    unfold e' toFactor
    rw [LinearEquiv.trans_apply,quotientEquiv_mk]
    exact recover_test i d red a V e R x
  have ext (z b : Factor d red a i V) (h : z.iso = b.iso) (k : z.test = b.test) : z = b := by
    cases z
    cases b
    cases h
    cases k
    rfl
  exact ext e' e h₀ hR

/-- A bijection of identifications, including all their choices. -/
def factorEquiv :
    {p : M →ₗ[K] d.nabla a // Function.Surjective p ∧ Function.Exact i p ∧
      V.Intertwines (d.costandard red a) p} ≃ Factor d red a i V where
  toFun p := toFactor i d red a V p.val p.property.2.1 p.property.1 p.property.2.2
  invFun e := ⟨_,ofFactor_surjective i d red a V e,ofFactor_exact i d red a V e,
    ofFactor_intertwines i d red a V e⟩
  left_inv p := Subtype.ext (ofFactor_toFactor i d red a V p.val _ _ _)
  right_inv e := toFactor_ofFactor i d red a V e

#print axioms toFactor
#print axioms factor_iff
#print axioms recover_test
#print axioms factorEquiv

end IndB.Borel
