import ChoiceBridgePairings
import CanonicalOrbitConsistency

/-!
Normalize a Cartier operator with exactly the dual recovered from
the residue class in the specified polynomial system. Recover polynomial
transitivity from corner evaluations for every denominator power.
-/

noncomputable section
namespace CanonicalOrbit.ChoiceBridge
open CharTwo CharTwo.Canonical CharTwo.Vertex.Injective CharTwo.Vertex.FRegular
open CharTwo.Vertex.Duality (Degree corner)
open CharTwo.Vertex.Free (System)
open PhaseTwo.ManuscriptVolume (Perfect Dilated)
open PhaseTwo.ManuscriptPicard (poly canonical)
open MvPolynomial Commutator
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K B R σ : Type} [Field K] [IsAlgClosed K] [CharP K 2] [Fintype σ]
  [CommRing R] [Algebra K R] [CharP R 2] [IsNoetherianRing R]
  {U : IndexedAlgebra K R ℤ} {m n : ℕ} {e j : ℤ} {w : Omega U n j}

section Absolute
variable {r : σ → R} (M : Residues U r Finset.univ m n) (L : Internal U)
  (hs : System K (Degree U) m r)

/-- The operator of the recovered perfect pairing, with evaluation as
the polynomial action. -/
abbrev residueOperator (hw : Generates w) : R →+ R :=
  letI := (aeval (R := K) r).toRingHom.toAlgebra
  letI : IsScalarTower K (MvPolynomial σ K) R := IsScalarTower.of_algebraMap_eq
    fun c => ((aeval (R := K) r).commutes c).symm
  letI : Module.Finite (MvPolynomial σ K) R := hs.finite
  operator (dual_perfect (fun _ => rfl) M L hs hw)

theorem residue_properties (hw : Generates w) {α : Kˣ → R ≃ₐ[K] R}
    (hα : ∀ i x, x ∈ U.space i ↔ ∀ c, α c x = (↑(c^i) : K) • x) :
    let C := residueOperator M L hs hw
    FLinear 1 C ∧
    (∀ u : R →+ R, FLinear 1 u → ∃! a : R, ∀ z, C (a*z) = u z) ∧
    ∀ c z, squared C (α c z) = (↑(c^j) : K) • α c (squared C z) := by
  let := (aeval (R := K) r).toRingHom.toAlgebra
  let : IsScalarTower K (MvPolynomial σ K) R := IsScalarTower.of_algebraMap_eq
    fun c => ((aeval (R := K) r).commutes c).symm
  let : Module.Finite (MvPolynomial σ K) R := hs.finite
  have hf := dual_perfect (fun _ => rfl) M L hs hw
  have hd := dual_degree hα (fun _ => rfl) M L hs w
  have hn : Fintype.card σ = n := M.card
  refine ⟨operator_linear hf, operator_generator hf, square_weight L hs hα (fun _ => rfl) hf ?_⟩
  rw [hn]
  exact hd

/-- This is the normalization in CanonicalOrbit.simultaneous on the
specified residue system, tested on all its generators of degree j. -/
def Normalized (j : ℤ) [Module R (sections U n)]
    (θ : sections U n ≃ₗ[R] canonical K (Fin n) R) : Prop :=
  ∀ v : Omega U n j, ∀ hv : Generates v, ∃ P : poly K (Fin n) R,
    P.val = symbol (squared (residueOperator M L hs hv)) n ∧
      ∀ a : R, θ (hv.sectionsEquiv L a) P = a

theorem normalizations (hw : Generates w)
    (ho : Order (squared (residueOperator M L hs hw)) n)
    {J : poly K (Fin n) R} (hj : J.val = symbol (squared (residueOperator M L hs hw)) n)
    (hJ : Function.Bijective (fun a : R => a • J)) :
    letI := hw.sectionModule L
    ∃! θ, Normalized M L hs j θ := by
  let := (aeval (R := K) r).toRingHom.toAlgebra
  let : IsScalarTower K (MvPolynomial σ K) R := IsScalarTower.of_algebraMap_eq
    fun c => ((aeval (R := K) r).commutes c).symm
  let : Module.Finite (MvPolynomial σ K) R := hs.finite
  exact simultaneous (fun _ => rfl) M L hs hw ho J hj hJ

theorem normalized_value [Module R (sections U n)]
    {θ : sections U n ≃ₗ[R] canonical K (Fin n) R} (hθ : Normalized M L hs j θ)
    (hw : Generates w) {J : poly K (Fin n) R}
    (hj : J.val = symbol (squared (residueOperator M L hs hw)) n)
    (hJ : Function.Bijective (fun a : R => a • J)) (a : R) :
    θ (hw.sectionsEquiv L a) = volumeEquiv hJ a := by
  obtain ⟨P, hP, hp⟩ := hθ w hw
  have eq : P = J := Subtype.ext (hP.trans hj.symm)
  subst P
  exact form_ext hJ ((hp a).trans (volumeEquiv_apply hJ a).symm)

end Absolute

variable [CommRing B] [Algebra K B] [CharP B 2] [IsNoetherianRing B]
  [Algebra B R] [IsScalarTower K B R] {V : IndexedAlgebra K B ℤ}
  {v : Omega V n e} {r : σ → B}
  (N : Residues V r Finset.univ m n) (M : Residues U (algebraMap B R ∘ r) Finset.univ m n)
  (T : Internal V) (L : Internal U)
  (hb : System K (Degree V) m r) (hs : System K (Degree U) m (algebraMap B R ∘ r))
  (hv : Generates v) (hw : Generates w)

/-- Both operators and the fraction test are recovered over the same
polynomial system. The linear map s need not preserve degrees. -/
theorem common_data :
    ∃ (_ : Algebra (MvPolynomial σ K) B) (_ : Algebra (MvPolynomial σ K) R)
      (_ : IsScalarTower (MvPolynomial σ K) B R)
      (g : B →ₗ[MvPolynomial σ K] MvPolynomial σ K)
      (f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K) (hg : Perfect g) (hf : Perfect f),
      residueOperator N T hb hv = operator hg ∧ residueOperator M L hs hw = operator hf ∧
      ∀ s : R →ₗ[B] B, (∀ z, g (s z) = f z) ↔
        ∀ l : ℕ, 0 < l → ∀ z, w (fraction M L hs l (-j) z) =
          v (fraction N T hb l (-e) (s z)) := by
  let P := MvPolynomial σ K
  let iB := (aeval (R := K) r).toRingHom.toAlgebra
  let iR := (aeval (R := K) (algebraMap B R ∘ r)).toRingHom.toAlgebra
  let : IsScalarTower K P B := IsScalarTower.of_algebraMap_eq
    fun c => ((aeval (R := K) r).commutes c).symm
  let : IsScalarTower K P R := IsScalarTower.of_algebraMap_eq
    fun c => ((aeval (R := K) (algebraMap B R ∘ r)).commutes c).symm
  let tower : IsScalarTower P B R := IsScalarTower.of_algebraMap_eq
    fun p => (comp_aeval_apply r (IsScalarTower.toAlgHom K B R) p).symm
  let : Module.Finite P B := hb.finite
  let : Module.Finite P R := hs.finite
  let g := dual N T hb (fun _ => rfl) v
  let f := dual M L hs (fun _ => rfl) w
  refine ⟨iB, iR, tower, g, f, dual_perfect (fun _ => rfl) N T hb hv,
    dual_perfect (fun _ => rfl) M L hs hw, rfl, rfl, fun s => ?_⟩
  let u := g.comp (s.restrictScalars P)
  have hu (l : ℕ) (hl : 0 < l) (x : R) :
      (u x).coeff (corner σ l) = v (fraction N T hb l (-e) (s x)) :=
    recover_corner N T hb v (s x) hl
  have eq : (∀ z, g (s z) = f z) ↔ f = u :=
    ⟨fun hh => LinearMap.ext fun z => (hh z).symm, fun hh z => DFunLike.congr_fun hh.symm z⟩
  rw [eq, dual_iff M L hs (fun _ => rfl)]
  exact forall_congr' fun l => forall_congr' fun hl =>
    forall_congr' fun x => by rw [hu l hl x]

variable [IsDomain R]

theorem commute_iff_fractions (s : R →ₗ[B] B) :
    (s ≠ 0 ∧ ∀ x, s (residueOperator M L hs hw x) = residueOperator N T hb hv (s x)) ↔
      ∀ l : ℕ, 0 < l → ∀ z, w (fraction M L hs l (-j) z) =
        v (fraction N T hb l (-e) (s z)) := by
  obtain ⟨_, _, _, _, _, hg, hf, he, he', h⟩ := common_data N M T L hb hs hv hw
  rw [he, he', commute_iff_factor hg hf s, h]

theorem common_forms {t : R →ₗ[B] B} (hp : Perfect t)
    (ht : ∀ l : ℕ, 0 < l → ∀ z, w (fraction M L hs l (-j) z) =
      v (fraction N T hb l (-e) (t z)))
    (hoB : Order (squared (residueOperator N T hb hv)) n)
    (hoR : Order (squared (residueOperator M L hs hw)) n)
    {I : poly K (Fin n) B} {J : poly K (Fin n) R}
    (hi : I.val = symbol (squared (residueOperator N T hb hv)) n)
    (hj : J.val = symbol (squared (residueOperator M L hs hw)) n)
    (hI : Function.Bijective (fun b : B => b • I))
    (hJ : Function.Bijective (fun a : R => a • J)) :
    OnPairings (forms hp hI hJ) ∧ ∀ Ψ, OnPairings Ψ → Ψ = forms hp hI hJ := by
  obtain ⟨_, _, _, _, _, hg, hf, he, he', h⟩ := common_data N M T L hb hs hv hw
  rw [he] at hoB hi
  rw [he'] at hoR hj
  have hΦ := on_pairings hg hf ((h t).mpr ht) hp hoB hoR hi hj hI hJ
  exact ⟨hΦ, fun _ hΨ => pairings_ext hg hf hΨ hΦ⟩

#print axioms residue_properties
#print axioms normalizations
#print axioms common_data
#print axioms commute_iff_fractions
#print axioms common_forms

end CanonicalOrbit.ChoiceBridge
end
