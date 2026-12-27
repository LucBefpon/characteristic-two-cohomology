import PhaseTwo.ManuscriptVolumePolynomialTower
import CharTwo.VertexGorenstein

/-!
# The canonical module via finite homogeneous Noether normalization
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}

open CharTwo.Vertex CharTwo.Vertex.Injective CharTwo.Vertex.Free
open CharTwo.Extension2C.PoincareAlgebra
open MvPolynomial
variable {σ B R : Type} [CommRing B] [CommRing R] [Algebra K B] [Algebra K R] [Fintype σ]
    {m : ℕ} {H : ℤ → B → Prop} {L : ℤ → R → Prop} {r : σ → B}
    {β : Kˣ → B ≃ₐ[K] B} {α : Kˣ → R ≃ₐ[K] R}

/-- The homogeneous parameter criterion. Every common-degree homogeneous
system of parameters admits an ordering that is a regular sequence. -/
def CohenMacaulay (K : Type) [Field K] [Algebra K R] (L : ℤ → R → Prop) : Prop :=
  ∀ (m : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ] (r : σ → R),
    System K L m r → Regular.Chain r ∅

/-- Full finite dual over the polynomial subring, even without any
regular-sequence hypothesis. The polynomial canonical module has generator
degree m times the number of parameters. The equality checks every degree
for the ring-linear isomorphism in both directions. -/
def Shift (α : Kˣ → R ≃ₐ[K] R) (L : ℤ → R → Prop) (m : ℕ) (r : σ → R) (k : ℤ) : Prop :=
  let P := MvPolynomial σ K
  let _ := (aeval (R := K) r).toRingHom.toAlgebra
  ∃ e : R ≃ₗ[R] Coind P R P, ∀ (i : ℤ) (x : R),
    L i x ↔ Dilated α ((m:ℤ) * Fintype.card σ - (i+k)) (e x).lin

structure CanonicalForm (α : Kˣ → R ≃ₐ[K] R) (L : ℤ → R → Prop) (D : ℕ) (k : ℤ) : Prop where
  grading : Nonempty (Regular.Grading (algebraMap K R) L)
  connected : Connected K L
  dimension : ringKrullDim R = ↑D
  iso : ∃ (m : ℕ) (σ : Type) (_ : Fintype σ) (r : σ → R),
    Fintype.card σ = D ∧ System K L m r ∧ Shift α L m r k
  gorenstein : CohenMacaulay K L → Gorenstein R

theorem shift_of_generator (hα : ∀ i x, L i x ↔ ∀ c, α c x = (↑(c^i) : K) • x)
    {r : σ → R} {k : ℤ} (hs : System K L m r)
    (hg : Generator α r ((m:ℤ)*Fintype.card σ - k)) :
    Shift α L m r k := by
  let := (aeval (R := K) r).toRingHom.toAlgebra
  let : IsScalarTower K (MvPolynomial σ K) R := IsScalarTower.of_algebraMap_eq fun c =>
    ((aeval (R := K) r).commutes c).symm
  obtain ⟨f,hf,he⟩ := hg
  refine ⟨hf.equiv,fun i x => ?_⟩
  rw [hα,show (m:ℤ)*Fintype.card σ - (i+k) = (m:ℤ)*Fintype.card σ - k - i by omega]
  exact weighted hf hs.injective he i x

theorem gorenstein_of_shift (G : Regular.Grading (algebraMap K R) L)
    {r : σ → R} {k : ℤ} (hs : System K L m r) (he : Shift α L m r k)
    (hc : CohenMacaulay K L) : Gorenstein R := by
  let P := MvPolynomial σ K
  let := (aeval (R := K) r).toRingHom.toAlgebra
  let : Module.Finite P R := hs.finite
  let := hs.finite_residue
  obtain ⟨U,hU,w,g,hQ,_⟩ := freeBasis_of_regular G hs.pos hs.degree (hc m σ r hs)
  obtain ⟨e,_⟩ := he
  exact ⟨IsNoetherianRing.of_finite P R,_,Injective.equiv e
    (Coind.bound hQ.moduleBasis (Injective.polynomial K σ P))⟩

end
end PhaseTwo.ManuscriptVolume
