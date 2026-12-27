import SpinCliffordRegular

/-!
# Scalar extension on the Clifford group, independent of a vector lift
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {R S : Type} [CommRing R] [CommRing S]

def blockMap (u : R →+* S) : Blocks n R →+* Blocks n S := u.mapMatrix.mapMatrix

theorem block_diag (u : R →+* S) (P : Mat n R) :
    blockMap u (diag P) = diag (P.map u) := by
  apply Matrix.ext
  intro i j
  change u.mapMatrix (diag P i j) = _
  rw [diag_apply,diag_apply]
  split
  · rfl
  exact map_zero _

theorem block_vector (u : R →+* S) (x : Space n alt R) :
    blockMap u (ι x).val = (ι (u ∘ x)).val := by
  apply Matrix.ext
  intro i j
  change u.mapMatrix (off (phi x) i j) = off (phi (u ∘ x)) i j
  rw [off_apply,off_apply]
  split
  · exact map_zero _
  exact phi_map x u

theorem block_algebra (u : R →+* S) (x : algebra n alt R) :
    blockMap u x.val ∈ algebra n alt S := by
  obtain ⟨x,hx⟩ := x
  change blockMap u x ∈ _
  unfold algebra at hx
  induction hx using Algebra.adjoin_induction with
  | mem b hb =>
    obtain ⟨y,rfl⟩ := hb
    change blockMap u (ι y).val ∈ _
    rw [block_vector]
    exact (ι _).property
  | algebraMap r =>
    have e : blockMap u (algebraMap R (Blocks n R) r) =
        algebraMap S (Blocks n S) (u r) := by
      rw [← diag.commutes r,block_diag,← diag.commutes (u r),
        Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,scalar_map]
    rw [e]
    exact (algebra n alt S).algebraMap_mem _
  | add b c _ _ hb hc => rw [map_add]; exact (algebra n alt S).add_mem hb hc
  | mul b c _ _ hb hc => rw [map_mul]; exact (algebra n alt S).mul_mem hb hc

def extendAlgebra (u : R →+* S) : algebra n alt R →+* algebra n alt S where
  toFun x := ⟨_,block_algebra u x⟩
  map_zero' := Subtype.ext (map_zero (blockMap u))
  map_one' := Subtype.ext (map_one (blockMap u))
  map_add' x y := Subtype.ext (map_add (blockMap u) x.val y.val)
  map_mul' x y := Subtype.ext (map_mul (blockMap u) x.val y.val)

theorem extend_vector (u : R →+* S) (x : Space n alt R) :
    extendAlgebra u (ι x) = ι (u ∘ x) := Subtype.ext (block_vector u x)

variable {K : Type} [Field K] [CharP K 2] [Algebra K R] [Algebra K S]

theorem base_spin (u : R →ₐ[K] S) (z : Spin n alt R) :
    ∃ w : Spin n alt S, coord w = (coord z).map u := by
  rcases subsingleton_or_nontrivial S with h|h
  · exact ⟨1,Subsingleton.elim _ _⟩
  let := u.toRingHom.domain_nontrivial
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  let := charP_of_injective_algebraMap (algebraMap K S).injective 2
  obtain ⟨g,hg,_⟩ := vector_exists z
  apply (coord_range _).mpr
  refine ⟨(pair_criterion _).mpr ?_,_,hg.map u.toRingHom⟩
  intro ha
  rw [← parity_map n u.toRingHom]
  exact ((pair_criterion _).mp (coord_mem z) ha).map u.toRingHom.mapMatrix

def transport (u : R →ₐ[K] S) : Spin n alt R →* Spin n alt S where
  toFun z := (base_spin u z).choose
  map_one' := coord_injective (by
                                  rw [(base_spin u 1).choose_spec,map_one,map_one]
                                  exact map_one u.toRingHom.mapMatrix)
  map_mul' z w := coord_injective (by
    rw [(base_spin u (z*w)).choose_spec,map_mul,map_mul,(base_spin u z).choose_spec,
      (base_spin u w).choose_spec]
    exact map_mul u.toRingHom.mapMatrix _ _)

theorem coord_transport (u : R →ₐ[K] S) (z : Spin n alt R) :
    coord (transport u z) = (coord z).map u := (base_spin u z).choose_spec

theorem transport_val (u : R →ₐ[K] S) (z : Spin n alt R) :
    (transport u z).val = extendAlgebra u.toRingHom z.val := by
  apply Subtype.ext
  change (transport u z).val.val = blockMap u.toRingHom z.val.val
  rw [coord_diag,coord_diag,coord_transport,block_diag]
  rfl

def spinFunctor (K : Type) [Field K] [CharP K 2] (n : ℕ) (alt : Bool) : GroupFunctor K where
  obj T _ _ := Spin n alt T
  group _ _ _ := inferInstance
  map := transport
  id _ _ _ _ := coord_injective (by rw [coord_transport]; rfl)
  comp _ _ _ := coord_injective (by rw [coord_transport,coord_transport,coord_transport]; rfl)

#print axioms transport_val

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
