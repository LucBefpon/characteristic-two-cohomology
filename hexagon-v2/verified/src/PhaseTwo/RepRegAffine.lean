import PhaseTwo.RepRegMinor

/-!
# From a differential formula to an étale arrow into affine space
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
variable {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {ι : Type} {x : R →ₐ[K] K} {v : ι → tangentSpace x}
    {f g : (R →ₐ[K] K) → V} {df dg : ι → V}
open MvPolynomial
variable {I : Type} [Fintype I] (b : Basis I K V)


def coordVec (z : MvPolynomial I K →ₐ[K] K) : V :=
  b.equivFun.symm (fun i => z (X i))

def atVec (a : V) : MvPolynomial I K →ₐ[K] K := aeval (b.equivFun a)

theorem coordVec_coord (z : MvPolynomial I K →ₐ[K] K) (i : I) :
    b.coord i (coordVec b z) = z (X i) :=
  congrFun (b.equivFun.apply_symm_apply _) i

theorem atVec_X (a : V) (i : I) : atVec b a (X i) = b.coord i a := aeval_X _ _

theorem atVec_coordVec (z : MvPolynomial I K →ₐ[K] K) :
    atVec b (coordVec b z) = z := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [atVec_X,coordVec_coord]

theorem coordVec_atVec (a : V) : coordVec b (atVec b a) = a := by
  apply b.equivFun.injective
  funext i
  exact (coordVec_coord b _ i).trans (atVec_X b a i)

def coordDir {z : MvPolynomial I K →ₐ[K] K} (d : tangentSpace z) : V :=
  b.equivFun.symm (fun i => d.val (X i))

theorem coordDir_coord {z : MvPolynomial I K →ₐ[K] K} (d : tangentSpace z) (i : I) :
    b.coord i (coordDir b d) = d.val (X i) :=
  congrFun (b.equivFun.apply_symm_apply _) i

theorem coordDir_bijective (z : MvPolynomial I K →ₐ[K] K) :
    Function.Bijective (coordDir b (z := z)) := by
  constructor
  · intro d e he
    have hx (i : I) : d.val (X i) = e.val (X i) := by
      rw [← coordDir_coord b,← coordDir_coord b,he]
    apply Subtype.ext
    apply LinearMap.ext
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [C_eq_algebraMap,tangent_scalar,tangent_scalar]
    | add p q hp hq => rw [map_add,map_add,hp,hq]
    | mul_X p i hp => rw [d.property,e.property,hp,hx]
  intro a
  let D : Derivation K (MvPolynomial I K) (MvPolynomial I K) :=
    MvPolynomial.mkDerivation K (fun i => C (b.coord i a))
  let d : tangentSpace z := ⟨z.toLinearMap.comp D.toLinearMap,by
    intro p q
    change z (D (p*q)) = z p * z (D q) + z q * z (D p)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]⟩
  refine ⟨d,?_⟩
  apply b.equivFun.injective
  funext i
  change b.coord i (coordDir b d) = b.coord i a
  rw [coordDir_coord]
  change z (D (X i)) = b.coord i a
  rw [show D (X i) = C (b.coord i a) from MvPolynomial.mkDerivation_X _ _ _,
    C_eq_algebraMap,z.commutes,Algebra.algebraMap_self_apply]

theorem coordVec_dAt {z : MvPolynomial I K →ₐ[K] K} (v : ι → tangentSpace z) :
    DAt v (coordVec b) (fun i => coordDir b (v i)) := by
  intro l
  refine ⟨∑ i, l (b i) • X i,fun x => ?_,fun j => ?_⟩
  · simp only [coordVec,Basis.equivFun_symm_apply,map_sum,map_smul,smul_eq_mul,mul_comm]
  simp only [coordDir,Basis.equivFun_symm_apply,map_sum,map_smul,smul_eq_mul,mul_comm]

theorem DAt.arrow (hf : DAt v f df) :
    ∃ φ : MvPolynomial I K →ₐ[K] R, (∀ z, z.comp φ = atVec b (f z)) ∧
      ∀ i, coordDir b (differential φ x (v i)) = df i := by
  choose a ha ha' using fun j => hf (b.coord j)
  let φ : MvPolynomial I K →ₐ[K] R := aeval a
  have hφ (j) : φ (X j) = a j := aeval_X _ _
  refine ⟨φ,fun z => ?_,fun i => ?_⟩
  · apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply,hφ,ha,atVec_X]
  apply b.equivFun.injective
  funext j
  change b.coord j _ = b.coord j _
  rw [coordDir_coord,differential_apply,hφ,ha']

theorem DAt.etale (hf : DAt v f df) (hv : Function.Bijective v) (hd : Function.Bijective df)
    (hs : InfSmooth K R) :
    ∃ φ : MvPolynomial I K →ₐ[K] R, (∀ z, z.comp φ = atVec b (f z)) ∧ JetAt φ x := by
  obtain ⟨φ,hφ,hdφ⟩ := hf.arrow b
  refine ⟨φ,hφ,jet_inverse hs ?_⟩
  apply (Function.Bijective.of_comp_iff _ hv).mp
  apply (Function.Bijective.of_comp_iff' (coordDir_bijective b _) _).mp
  rwa [show coordDir b ∘ differential φ x ∘ v = df from funext hdφ]


end PhaseTwo.Rep
