import PhaseTwo.ManuscriptEarlyLocalCoords

/-! # Extending the regular germ in the slice variables -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Slice
open CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep Germ Stabilization CharTwo.Local.Pairs MvPolynomial

variable {W J : Type} [AddCommGroup W] [Module K W] [Fintype J]
  [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A} {y : G.lie}
  {hy : G.rsq y = 0} {P : Law K W J}

variable {n : ℕ} (b : Module.Basis (Fin n) K (orbitImage y))
local notation "Nι" => Fin n
local notation "o" => O K (Slots Nι J)
local notation "Rloc" => RingAt (o)
local notation "q" => Germ.eval (o)
local notation "T" => total Nι P.D
local notation "δ" => Germ.differential (o) (T)
local notation "ρ" => rename (z (I := Nι) (J := J)) (R := K)

variable (s : Data hy P)

def extend (n : ℕ) : G.Q →ₐ[K] RingAt (O K (Slots (Fin n) J)) :=
  (germMap (rename z) (origin_rename K J n)).comp s.pull

theorem extend_point : (q).comp (extend s n) = G.model.atVector y := by
  apply AlgHom.ext
  intro a
  rw [AlgHom.comp_apply,extend,AlgHom.comp_apply,germMap_eval]
  exact DFunLike.congr_fun s.point a

theorem extend_chain (a : G.Q) : extend s n (G.polyD.d a) = (δ).d (extend s n a) := by
  rw [extend,AlgHom.comp_apply,AlgHom.comp_apply,s.chain,
    germMap_chain (D := P.D) (E := (T)) (ρ) _ (fun a => dz_poly P.D a)]

theorem extend_deriv (a : tangentSpace (o)) :
    (tangent (o) a).val.comp (G.vector (extend s n)) =
      (s.rep (coords b P a).2.1).val.lin := by
  rw [coords_second,← s.deriv]
  apply LinearMap.ext
  intro t
  exact germMap_tangent (ρ) (origin_rename K J n) a (G.vector s.pull t)

omit [Fintype J] in
theorem residue_d (P : Law K W J) (n : ℕ) (a : RingAt (O K (Slots (Fin n) J))) :
    Germ.eval (O K (Slots (Fin n) J))
      ((Germ.differential _ (total (Fin n) P.D)).d a) = 0 :=
  differential_eval _ _ (O_d P.D n P.quadratic.origin.annihilates) a

end Slice

end
end PhaseTwo.Manuscript.Local
