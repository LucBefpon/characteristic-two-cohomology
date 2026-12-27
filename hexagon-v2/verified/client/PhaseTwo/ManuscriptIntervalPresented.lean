import PhaseTwo.ManuscriptIntervalPresentation
import PhaseTwo.RepProductMove

/-! # Corollary 9.4. The common chart and its two principal-open models -/

namespace PhaseTwo.ManuscriptInterval
noncomputable section
open CharTwo CharTwo.OrbitOpen PhaseTwo.Multiplicity PhaseTwo.Chart
open PhaseTwo.Etale PhaseTwo.EtaleNeighborhood
open CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 85000

variable {K A B S T U V : Type} [Field K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    [CommRing U] [Algebra K U] [CommRing V] [Algebra K V]
    {p : A →ₐ[K] B} {q : S →ₐ[K] T} {r : U →ₐ[K] V}
    {f : A →ₐ[K] U} {g : B →ₐ[K] V} {j : S →ₐ[K] U} {k : T →ₐ[K] V}
    {x : B →ₐ[K] K} {y : T →ₐ[K] K} {v : V →ₐ[K] K}

open MvPolynomial

def Presented (p : A →ₐ[K] B) (q : S →ₐ[K] T) (x : B →ₐ[K] K) (y : T →ₐ[K] K)
    (n : ℕ) : Prop :=
  Principal p (mapAlgHom (σ := Fin n) q) x (origin y n) ∧
  SchemeModelAt (x.comp p) (origin (y.comp q) n) ∧ SchemeModelAt x (origin y n)

theorem Restricts.presented [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] [Algebra.FiniteType K S] {n : ℕ}
    (h : Restricts p q x y n) : Presented p q x y n := by
  let := poly_type K (Fin n) S
  have hp := Diagram.principal h
  obtain ⟨hu,hv⟩ := hp.schemes
  rw [Rep.origin_map] at hu
  exact ⟨hp,hu,hv⟩

/-- Both scheme models, with the ambient evaluations fixed separately. -/
def AtMarks (p : A →ₐ[K] B) (q : S →ₐ[K] T) (x : B →ₐ[K] K) (y : T →ₐ[K] K)
    (u : A →ₐ[K] K) (w : S →ₐ[K] K) (n : ℕ) : Prop :=
  Function.Surjective p ∧ Function.Surjective (mapAlgHom (σ := Fin n) q) ∧
  x.comp p = u ∧ y.comp q = w ∧
  Principal p (mapAlgHom (σ := Fin n) q) x (origin y n) ∧
  SchemeModelAt u (origin w n) ∧ SchemeModelAt x (origin y n)

theorem Restricts.atMarks [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] [Algebra.FiniteType K S] {n : ℕ}
    {u : A →ₐ[K] K} {w : S →ₐ[K] K} (h : Restricts p q x y n)
    (hu : x.comp p = u) (hw : y.comp q = w) : AtMarks p q x y u w n := by
  subst u w
  exact ⟨h.1,h.2.1,rfl,rfl,h.presented⟩

end
end PhaseTwo.ManuscriptInterval
