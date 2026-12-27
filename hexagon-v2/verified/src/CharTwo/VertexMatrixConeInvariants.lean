import CharTwo.VertexMatrixConeFirst

/-!
# Matrix conjugation and first-kernel invariants

The matrix equations defining the group, entrywise squares defining
its Frobenius kernel and matrix conjugation suffice to state invariance.
The action formula and the invariance test use every K-algebra, including
nonreduced algebras even though the coordinate ring itself is reduced.
-/
namespace CharTwo.AffineGroup.Representation
noncomputable section
set_option autoImplicit false

variable {K A M R S ι : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} (V : G.Representation M) (b : Module.Basis ι K M)
    [Fintype ι] [DecidableEq ι]

def matrixInvariants (U : Matrix ι ι R) : Subalgebra K R where
  carrier := {z | ∀ (S : Type) [CommRing S] [Algebra K S] (p q : R →ₐ[K] S)
    (u : Matrix.GeneralLinearGroup ι S), V.inMatrixFirst b u →
      U.map q = u.inv * U.map p * u.val → q z = p z}
  algebraMap_mem' c _ _ _ p q _ _ _ := (q.commutes c).trans (p.commutes c).symm
  zero_mem' _ _ _ p q _ _ _ := (map_zero q).trans (map_zero p).symm
  one_mem' _ _ _ p q _ _ _ := (map_one q).trans (map_one p).symm
  add_mem' {x y} hx hy S _ _ p q u hu he := by
    rw [map_add,map_add,hx S p q u hu he,hy S p q u hu he]
  mul_mem' {x y} hx hy S _ _ p q u hu he := by
    rw [map_mul,map_mul,hx S p q u hu he,hy S p q u hu he]

structure ByConjugation (U : Matrix ι ι R) (X : G.AlgebraAction R) : Prop where
  separates : ∀ (S : Type) [CommRing S] [Algebra K S],
    Function.Injective (fun p : R →ₐ[K] S => U.map p)
  formula : ∀ (S : Type) [CommRing S] [Algebra K S] (p : R →ₐ[K] S) (g : G.Point S),
    U.map (X.point p g) = (V.pointGL b S g).inv * U.map p * (V.pointGL b S g).val

theorem matrix_separates :
    Function.Injective (fun p : V.MatrixCone b →ₐ[K] S => (V.universalMatrix b).map p) := by
  intro p q he
  have eq : p.comp (V.matrixQuotient b) = q.comp (V.matrixQuotient b) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,j⟩
    exact congrArg (fun m : Matrix ι ι S => m i j) he
  apply AlgHom.ext
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (V.nullIdeal b).radical x
  exact DFunLike.congr_fun eq a

namespace ClosedInGL
variable [CharP K 2] {V b} (h : V.ClosedInGL b)
include h

theorem invariants_eq {U : Matrix ι ι R} {X : G.AlgebraAction R}
    (a : V.ByConjugation b U X) : V.matrixInvariants b U = X.firstInvariants := by
  apply Subalgebra.ext
  intro x
  constructor
  · intro hx S _ _ p g hg
    exact hx S p (X.point p g) (V.pointGL b S g)
      ((h.first_criterion _).mpr ⟨g,rfl,hg⟩) (a.formula S p g)
  intro hx S _ _ p q u hu he
  obtain ⟨g,rfl,hg⟩ := (h.first_criterion _).mp hu
  have e : q = X.point p g := a.separates S (he.trans (a.formula S p g).symm)
  rw [e]
  exact hx S p g hg

variable [Algebra.FiniteType K A] (s : G.Smooth)

theorem matrix_action_exists :
    ∃ X : G.AlgebraAction (V.MatrixCone b), X.Equivariant (G.coneAction s) h.coneRingEquiv.toAlgHom :=
  AlgebraAction.exists_of_injective _ _ h.coneRingEquiv.injective
    (fun _ _ => h.coneRingEquiv.surjective _)

def matrixAction : G.AlgebraAction (V.MatrixCone b) := (h.matrix_action_exists s).choose

theorem matrix_equivariant :
    (h.matrixAction s).Equivariant (G.coneAction s) h.coneRingEquiv.toAlgHom :=
  (h.matrix_action_exists s).choose_spec

theorem matrix_conjugation : V.ByConjugation b (V.universalMatrix b) (h.matrixAction s) := by
  refine ⟨fun _ _ _ => V.matrix_separates b,?_⟩
  intro S _ _ p g
  have e : (p.comp h.coneRingEquiv.symm.toAlgHom).comp h.coneRingEquiv.toAlgHom = p := by
    apply AlgHom.ext
    intro x
    change p (h.coneRingEquiv.symm (h.coneRingEquiv x)) = p x
    rw [AlgEquiv.symm_apply_apply]
  generalize hp : p.comp h.coneRingEquiv.symm.toAlgHom = q at e
  rw [←e,←h.matrix_equivariant s,h.coneRingEquiv_matrix,h.coneRingEquiv_matrix,
    V.coneMatrix_conjugate,←pointMatrix_inv]
  rfl

theorem matrix_invariants :
    V.matrixInvariants b (V.universalMatrix b) = (h.matrixAction s).firstInvariants :=
  h.invariants_eq (h.matrix_conjugation s)

theorem matrix_lie_invariants :
    V.matrixInvariants b (V.universalMatrix b) = (h.matrixAction s).lieInvariants :=
  (h.matrix_invariants s).trans (h.matrixAction s).first_eq_lie

theorem mem_matrix_invariants (x : V.MatrixCone b) :
    x ∈ V.matrixInvariants b (V.universalMatrix b) ↔
      h.coneRingEquiv x ∈ (G.coneAction s).firstInvariants := by
  rw [h.matrix_invariants s]
  constructor
  · exact fun hx => AlgebraAction.Equivariant.on_first (h.matrix_equivariant s) hx
  intro hx S _ _ p g hg
  let q := p.comp h.coneRingEquiv.symm.toAlgHom
  have e : q.comp h.coneRingEquiv.toAlgHom = p := by
    apply AlgHom.ext
    intro z
    change p (h.coneRingEquiv.symm (h.coneRingEquiv z)) = p z
    rw [AlgEquiv.symm_apply_apply]
  rw [←e,←h.matrix_equivariant s,AlgHom.comp_apply,AlgHom.comp_apply]
  exact hx S q g hg

def invariantEquiv :
    V.matrixInvariants b (V.universalMatrix b) ≃ₐ[K] (G.coneAction s).firstInvariants :=
  AlgEquiv.ofBijective
    ((h.coneRingEquiv.toAlgHom.comp (V.matrixInvariants b (V.universalMatrix b)).val).codRestrict _
      (fun x => (h.mem_matrix_invariants s x.val).mp x.property))
    ⟨fun _ _ e => Subtype.ext (h.coneRingEquiv.injective (congrArg Subtype.val e)),fun y => by
      refine ⟨⟨h.coneRingEquiv.symm y.val,(h.mem_matrix_invariants s _).mpr ?_⟩,
        Subtype.ext (h.coneRingEquiv.apply_symm_apply y.val)⟩
      rw [AlgEquiv.apply_symm_apply]
      exact y.property⟩

theorem invariantEquiv_val (x : V.matrixInvariants b (V.universalMatrix b)) :
    (h.invariantEquiv s x).val = h.coneRingEquiv x.val := rfl

end ClosedInGL
end
end CharTwo.AffineGroup.Representation
