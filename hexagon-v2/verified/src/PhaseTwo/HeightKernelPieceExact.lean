import PhaseTwo.HeightKernelQuotient

/-! # Exactness of the successive quotient sequence under strict maps -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo.HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
variable {K M N D : Type} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup D] [Module K D]
    {P Q : Submodule K M} {P' Q' : Submodule K N}


def pieceMap (f : M →ₗ[K] N) (hp : ∀ x ∈ P, f x ∈ P') (hq : ∀ x ∈ Q, f x ∈ Q') :
    Piece P Q →ₗ[K] Piece P' Q' :=
  (P.comap Q.subtype).mapQ (P'.comap Q'.subtype)
    ((f.comp Q.subtype).codRestrict Q' fun x => hq x.val x.property)
    fun x hx => hp x.val hx

theorem pieceMap_project (f : M →ₗ[K] N)
    (hp : ∀ x ∈ P, f x ∈ P') (hq : ∀ x ∈ Q, f x ∈ Q') (x : Q) :
    pieceMap f hp hq (project P Q x) = project P' Q' ⟨f x.val,hq _ x.property⟩ := rfl

def pieceIn (P Q S : Submodule K M) : Piece (S ⊓ P) (S ⊓ Q) →ₗ[K] Piece P Q :=
  pieceMap LinearMap.id (fun _ hx => hx.2) (fun _ hx => hx.2)

theorem pieceIn_project (P Q S : Submodule K M) (x : ↥(S ⊓ Q)) :
    pieceIn P Q S (project _ _ x) = project P Q ⟨x.val,x.property.2⟩ := rfl

theorem pieceIn_injective (P Q S : Submodule K M) : Function.Injective (pieceIn P Q S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y
  obtain ⟨x,rfl⟩ := project_onto _ _ y
  rw [pieceIn_project,project_zero,project_zero]
  exact fun h => ⟨x.property.1,h⟩

variable {f : M →ₗ[K] N} (hp : P.map f = P') (hq : Q.map f = Q')

def pieceOut : Piece P Q →ₗ[K] Piece P' Q' :=
  pieceMap f (fun x hx => hp.le ⟨x,hx,rfl⟩) (fun x hx => hq.le ⟨x,hx,rfl⟩)

theorem pieceOut_project (x : Q) :
    pieceOut hp hq (project P Q x) =
      project P' Q' ⟨f x.val,hq.le ⟨_,x.property,rfl⟩⟩ := rfl

theorem pieceOut_onto : Function.Surjective (pieceOut hp hq) := by
  intro y
  obtain ⟨z,rfl⟩ := project_onto P' Q' y
  obtain ⟨x,hx,e⟩ := hq.ge z.property
  exact ⟨project P Q ⟨x,hx⟩,congrArg (project P' Q') (Subtype.ext e)⟩

theorem piece_exact (i : P ≤ Q) :
    Function.Exact (pieceIn P Q (LinearMap.ker f)) (pieceOut hp hq) := by
  intro y
  obtain ⟨x,rfl⟩ := project_onto P Q y
  constructor
  · rw [pieceOut_project,project_zero]
    intro hz
    obtain ⟨z,hz,he⟩ := hp.ge hz
    let w : ↥(LinearMap.ker f ⊓ Q) :=
      ⟨x.val-z,LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self]),
        Q.sub_mem x.property (i hz)⟩
    refine ⟨project _ _ w,?_⟩
    change project P Q (x - ⟨z,i hz⟩) = project P Q x
    rw [map_sub,(project_zero (P := P) (⟨z,i hz⟩ : Q)).mpr hz,sub_zero]
  rintro ⟨z,hz⟩
  obtain ⟨w,rfl⟩ := project_onto _ _ z
  rw [← hz,pieceIn_project,pieceOut_project,project_zero]
  change f w.val ∈ P'
  rw [LinearMap.mem_ker.mp w.property.1]
  exact P'.zero_mem

theorem piece_exact_test (i : P ≤ Q) (R : Type) [CommRing R] [Algebra K R] :
    Function.Injective ((pieceIn P Q (LinearMap.ker f)).baseChange R) ∧
    Function.Exact ((pieceIn P Q (LinearMap.ker f)).baseChange R) ((pieceOut hp hq).baseChange R) ∧
    Function.Surjective ((pieceOut hp hq).baseChange R) :=
  ⟨Representation.injective_test R (pieceIn_injective _ _ _),
    Representation.exact_test R (piece_exact hp hq i) (pieceOut_onto hp hq),
    LinearMap.baseChange_surjective R (pieceOut_onto hp hq)⟩


end
end PhaseTwo.HeightKernel
