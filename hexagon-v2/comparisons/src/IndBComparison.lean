import IndBAction
import CharTwo.SymbolAdjunction
import CharTwo.VertexRationalExact

/-!
The actual costandard modules and action of Theorem B, compared with
global sections of the contracted product. This is over every commutative
test algebra, with naturality and the action on the same equivalence.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A R S T : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  {G : AffineGroup K A} {F : G.Flag}

theorem closed (F : G.Flag) : (Hull.incl F.minus).ClosedImmersion := Hull.onto F.minus

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
  (d : F.Data) (red : G.Reductive) (a : F.P)

abbrev Sections (R : Type) [CommRing R] [Algebra K R] :=
  H0 (closed F) (d.lowerCharacter red a) R

abbrev act (R : Type) [CommRing R] [Algebra K R] :=
  H0.action (closed F) (d.lowerCharacter red a) R

local notation "sep" => G.separating_of_smooth red.smooth

theorem image_eq (R : Type) [CommRing R] [Algebra K R] :
    ((d.sectionCoordinate red a).baseChange R).range =
      covariant (Hull.incl F.minus) (d.lowerCharacter red a) R := by
  apply Submodule.ext
  intro x
  rw [d.nabla_base]
  exact ⟨fun h S _ _ => h S,fun h S _ _ => @h S _ _⟩

def coordinateEquiv (R : Type) [CommRing R] [Algebra K R] :
    (R ⊗[K] ↥(d.nabla a)) ≃ₗ[R] covariant (Hull.incl F.minus) (d.lowerCharacter red a) R :=
  (LinearEquiv.ofInjective ((d.sectionCoordinate red a).baseChange R)
    (Representation.injective_test R (Induced.inj sep d.weights a))).trans
    (LinearEquiv.ofEq _ _ (image_eq d red a R))

/-- The desired comparison, with the original induced module on the left. -/
def over (R : Type) [CommRing R] [Algebra K R] :
    (R ⊗[K] ↥(d.nabla a)) ≃ₗ[R] Sections d red a R :=
  (coordinateEquiv d red a R).trans
    (H0.regularLinear (closed F) (d.lowerCharacter red a) R).symm

theorem over_value (x : R ⊗[K] ↥(d.nabla a)) (f : R →ₐ[K] S) (g : G.Point S) :
    (over d red a R x).value f g =
      eval f g ((d.sectionCoordinate red a).baseChange R x) := by
  rw [←H0.linear_eval,over,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem over_tmul (r : R) (x : d.nabla a) (f : R →ₐ[K] S) (g : G.Point S) :
    (over d red a R (r ⊗ₜ[K] x)).value f g =
      f r * g.eval (d.sectionCoordinate red a x) := by
  rw [over_value,LinearMap.baseChange_tmul,eval_tmul]

theorem over_natural (i : R →ₐ[K] S) (x : R ⊗[K] ↥(d.nabla a)) :
    (over d red a R x).restrict i =
      over d red a S (TensorProduct.map i.toLinearMap LinearMap.id x) := by
  apply H0.ext
  intro T _ _ f g
  rw [H0.restrict_value]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add,map_add,H0.value_add,H0.value_add,hx,hy]
  | tmul r x =>
    rw [TensorProduct.map_tmul,LinearMap.id_apply,over_tmul,over_tmul]
    rfl

theorem over_at_base (x : R ⊗[K] ↥(d.nabla a)) (g : G.Point R) :
    (over d red a R x).value (AlgHom.id K R) g = Induced.value sep d.weights a g x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,H0.value_add,hx,hy,map_add]
  | tmul r x => rw [over_tmul,Induced.value_tmul]; rfl

theorem over_at_test (x : R ⊗[K] ↥(d.nabla a)) (f : R →ₐ[K] S) (g : G.Point S) :
    (over d red a R x).value f g =
      Induced.value sep d.weights a g (TensorProduct.map f.toLinearMap LinearMap.id x) := by
  rw [←over_at_base,←over_natural,H0.restrict_value]
  rfl

/-- The geometric translation on sections agrees on every test ring
with the costandard coaction, including arbitrary sums of pure tensors. -/
theorem equivariant (u : G.Point R) (x : R ⊗[K] ↥(d.nabla a)) :
    over d red a R ((d.costandard red a).onTest R u x) =
      act d red a R u (over d red a R x) := by
  change _ = H0.translate u (over d red a R x)
  apply H0.ext
  intro S _ _ f g
  rw [H0.translate_value,over_at_test,over_at_test,Representation.onTest_natural]
  exact Induced.onTest sep d.weights a _ _ _

/-- Ground-field identification for use in the external section sum. -/
def ground : d.nabla a ≃ₗ[K] Sections d red a K :=
  (TensorProduct.lid K ↥(d.nabla a)).symm.trans (over d red a K)

theorem ground_value (x : d.nabla a) (f : K →ₐ[K] S) (g : G.Point S) :
    (ground d red a x).value f g = g.eval (d.sectionCoordinate red a x) := by
  change (over d red a K ((1 : K) ⊗ₜ[K] x)).value f g = _
  rw [over_tmul,map_one,one_mul]

theorem ground_point (x : d.nabla a) (g : G.Point K) :
    (ground d red a x).value (AlgHom.id K K) g = x.val g := by
  rw [ground_value,d.coordinate_value]

theorem extend_ground (x : d.nabla a) (R : Type) [CommRing R] [Algebra K R] :
    (ground d red a x).restrict (Algebra.ofId K R) = over d red a R ((1 : R) ⊗ₜ[K] x) := by
  apply H0.ext
  intro S _ _ f g
  rw [H0.restrict_value,ground_value,over_tmul,map_one,one_mul]

/-- The diagram with the release's general induction object commutes
in every frame. The map q is the very one from RationalInduction. -/
theorem induction_triangle :
    ∃ q : (d.nabla a) ≃ₗ[K] ((Hull.incl F.minus).sections (d.lowerCharacter red a)),
      (d.costandard red a).Intertwines
        ((Hull.incl F.minus).inductionRep (d.lowerCharacter red a)) q.toLinearMap ∧
      ∀ (x : d.nabla a) (S : Type) [CommRing S] [Algebra K S] (f : K →ₐ[K] S)
        (g : G.Point S), (ground d red a x).value f g = g.eval (q x).val := by
  obtain ⟨q,⟨hq,he⟩,_⟩ := (d.induction_adjunction red a).2.1
  refine ⟨q,hq,?_⟩
  intro x S _ _ f g
  rw [ground_value,he]

#print axioms over
#print axioms over_natural
#print axioms equivariant
#print axioms ground
#print axioms induction_triangle

end IndB.Borel
