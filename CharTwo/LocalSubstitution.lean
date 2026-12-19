import CharTwo.LocalNormal
import CharTwo.LocalDoubling

/-!
# The algebra of normal representatives

The coefficient algebra consists of polynomials on the quotient
coordinates z. Each outer polynomial variable has image uᵢ².
Restriction to v = 0 detects these representatives over any field.
-/

namespace CharTwo.Local.Pairs
noncomputable section
open MvPolynomial
variable {I J K : Type} [Field K]
local notation "A" => Q (Slots I J) K

abbrev Rep (I J K : Type) [Field K] := MvPolynomial I (Q J K)

/-- Send the outer variables to u² and the coefficient algebra to z. -/
def embed : Rep I J K →ₐ[K] Q (Slots I J) K where
  __ := eval₂Hom (rename (z (I := I) (J := J)) (R := K)).toRingHom (fun i => X (u i) ^ 2)
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply K (Q J K) (Rep I J K), ← C_eq_algebraMap]
    change eval₂Hom _ _ (C _) = _
    rw [eval₂Hom_C]
    exact (rename z).commutes c

theorem embed_X (i : I) :
    embed (J := J) (K := K) (X i) = X (u i) ^ 2 := eval₂Hom_X' _ _ _

theorem embed_C (p : Q J K) :
    embed (I := I) (C p) = rename z p := eval₂Hom_C _ _ _

/-- Restrict a polynomial to the linear kernel v = 0. -/
def restrict : Q (Slots I J) K →ₐ[K] Rep I J K :=
  aeval (Sum.elim X (Sum.elim (fun j => C (X j)) (fun _ => 0)))

theorem restrict_u (i : I) : restrict (J := J) (K := K) (X (u i)) = X i := aeval_X _ _
theorem restrict_z (j : J) : restrict (I := I) (K := K) (X (z j)) = C (X j) := aeval_X _ _
theorem restrict_v (i : I) : restrict (J := J) (K := K) (X (v i)) = 0 := aeval_X _ _

theorem restrict_rename (p : Q J K) :
    restrict (I := I) (rename z p) = C p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [rename_C, C_eq_algebraMap, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K (Q J K) (Rep I J K)]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp => rw [map_mul, map_mul, hp, rename_X, restrict_z, map_mul]

theorem restrict_embed (p : Rep I J K) :
    restrict (embed p) = double I (Q J K) p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [embed_C, restrict_rename, double_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, embed_X, map_pow, restrict_u, map_mul, double_X]

theorem normal_in_range {p : A} (hp : Normal p) : p ∈ (embed (I:=I) (J:=J) (K:=K)).range := by
  let S := (embed (I:=I) (J:=J) (K:=K)).range
  rw [p.as_sum]
  apply S.sum_mem
  intro a ha
  rw [monomial_eq, Finsupp.prod]
  apply S.mul_mem (S.algebraMap_mem _)
  apply S.prod_mem
  intro s hs
  rcases s with i | j | i
  · obtain ⟨n, hn⟩ := (hp a ha i).2
    change X (u i) ^ a (u i) ∈ S
    rw [hn, ← two_mul, pow_mul]
    exact S.pow_mem ⟨X i, embed_X _⟩ n
  · exact S.pow_mem ⟨C (X j), (embed_C _).trans (rename_X _ j)⟩ _
  · exact (Finsupp.mem_support_iff.mp hs (hp a ha i).1).elim

variable {P : Split (Slots I J) K} (h : Paired P)
include h

theorem restrict_d (p : A) : restrict (P.d₀ p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [C_eq_algebraMap, Derivation.map_algebraMap, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, zero_add]
  | mul_X p s hp =>
    have he : restrict (P.d₀ (X s)) = 0 := by
      rcases s with i | j | i
      · rw [h.du, restrict_v]
      · rw [h.dz, map_zero]
      · rw [h.dv, map_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      he, hp, mul_zero, mul_zero, add_zero]

theorem d_rename (p : Q J K) : P.d₀ (rename z p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [rename_C, C_eq_algebraMap, Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, zero_add]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, rename_X, h.dz, hp, smul_zero, smul_zero, add_zero]

theorem d_embed [CharP K 2] (p : Rep I J K) : P.d₀ (embed p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [embed_C, d_rename h]
  | add p q hp hq => rw [map_add, map_add, hp, hq, zero_add]
  | mul_X p i hp =>
    have he : P.d₀ (X (u i) ^ 2) = 0 := P.first.sq_cycle _
    rw [map_mul, Derivation.leibniz, embed_X, he, hp, smul_zero, smul_zero, add_zero]

end
end CharTwo.Local.Pairs
