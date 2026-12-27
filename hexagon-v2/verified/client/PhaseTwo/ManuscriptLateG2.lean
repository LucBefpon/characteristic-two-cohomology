import PhaseTwo.ManuscriptLateTorsor
import AstraSprint.SL4G2Frame

/-! # Example 11.5, the α₂-torsor from the SL₄ cone to the G₂ cone

Adjust the given section by the scalar identity so that its first diagonal
entry vanishes. This gives precisely the printed coordinate z₁₁. We check
translation by the scalar identity on all sixteen matrix coordinates.
-/

namespace PhaseTwo.ManuscriptLate
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.G2SL4 CharTwo.DegreeTable
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] SL4.finite_type

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] {G : AffineGroup K A}

private abbrev entry (K : Type) [Field K] [CharP K 2] (i j : Fin 4) :=
  (SL4.group K).jetCovector (SL4.entry K i j)

private theorem entry_I (i j : Fin 4) :
    entry K i j (SL4.I_lie K) = if i = j then 1 else 0 := by
  change (SL4.lieEquiv K ((SL4.lieEquiv K).symm (I4 K))).val i j = _
  rw [LinearEquiv.apply_symm_apply]
  exact Matrix.one_apply

/-- Matrix coordinates on the reduced SL₄ cone. The first index in Lean is 0. -/
abbrev z (K : Type) [Field K] [CharP K 2] (i j : Fin 4) : (SL4.group K).Cone :=
  (SL4.group K).polyD.restrict (SL4.Z K i j)

variable (L : LieIsoPsl4 G)

private def firstSection : G.lie →ₗ[K] (SL4.group K).lie :=
  L.stdSection - ((entry K 0 0).comp L.stdSection).smulRight (SL4.I_lie K)

private theorem firstSection_apply (x : G.lie) :
    firstSection L x = L.stdSection x - entry K 0 0 (L.stdSection x) • SL4.I_lie K := rfl

private theorem rightInv (x : G.lie) : L.sl4ToG (firstSection L x) = x := by
  rw [firstSection_apply,map_sub,map_smul,L.sl4ToG_I_lie,smul_zero,sub_zero,L.stdSection_right_inv]

private theorem coordinate :
    L.sectionCoord (firstSection L) (rightInv L) = entry K 0 0 := by
  have hsec (x : G.lie) : entry K 0 0 (firstSection L x) = 0 := by
    rw [firstSection_apply,map_sub,map_smul,entry_I,ite_eq_left rfl,smul_eq_mul,mul_one,sub_self]
  apply LinearMap.ext
  intro x
  have he := congrArg (entry K 0 0) (L.sectionCoord_decomp (firstSection L) (rightInv L) x)
  rw [map_add,hsec,map_smul,entry_I,ite_eq_left rfl,smul_eq_mul,mul_one,zero_add] at he
  exact he.symm

private theorem u_eq : L.uCone (firstSection L) (rightInv L) = z K 0 0 := by
  rw [LieIsoPsl4.uCone,coordinate]
  rfl

variable [Algebra.FiniteType K A]

theorem sl4_torsor_of_iso [IsAlgClosed K] (red : G.Reductive) {F : G.Flag} {d : F.Data}
    (ht : HasType d typeG2) (sc : SimplyConnected ht) : AlphaTwoTorsor L.pullCone (z K 0 0) := by
  let := SL4.cone_isDomain K
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let := Algebra.FiniteType.isNoetherianRing K G.Cone
  rw [← u_eq L]
  exact alphaTwo_of_quadratic L.pullCone _ _ (L.cone_u_sq (firstSection L) (rightInv L))
    (L.cone_span _ _) (L.cone_linearIndependent red ht sc _ _)

/-- Example 11.5. The actual cone map induced by the type G₂ isomorphism
is an α₂-torsor with free basis 1, z₁₁. -/
theorem sl4_torsor [IsAlgClosed K] (red : G.Reductive) {F : G.Flag} {d : F.Data}
    (ht : HasType d typeG2) (sc : SimplyConnected ht) :
    AlphaTwoTorsor (AstraSprint.SL4.lieIsoPsl4_of_G2 red ht sc).pullCone (z K 0 0) :=
  sl4_torsor_of_iso _ red ht sc

private theorem pull_linear (f : G.lie →ₗ[K] K) :
    L.pullCone (G.polyD.restrict (G.model.linear f)) =
      (SL4.group K).polyD.restrict ((SL4.group K).model.linear (f.comp L.sl4ToG.toLinearMap)) := by
  change groupPolyConeEquiv (SL4.group K)
    (((restrictedLieOfGroup (SL4.group K)).polyD (SL4.group K).lieBasis).restrict
      (RestrictedLie.pullQ L.sl4ToG (SL4.group K).lieBasis G.lieBasis
        (RestrictedLie.polyLinear G.lieBasis f))) = _
  rw [RestrictedLie.pullQ_linear,groupPolyConeEquiv_restrict]
  rfl

private theorem z_split (i j : Fin 4) :
    z K i j = L.pullCone
      (G.polyD.restrict (G.model.linear ((entry K i j).comp (firstSection L)))) +
      (if i = j then z K 0 0 else 0) := by
  let H := SL4.group K
  let f := ((entry K i j).comp (firstSection L)).comp L.sl4ToG.toLinearMap
  have he (x : H.lie) : entry K i j x = f x + entry K 0 0 x * (if i = j then 1 else 0) := by
    have e := congrArg (entry K i j) (L.sectionCoord_decomp (firstSection L) (rightInv L) x)
    rw [map_add,map_smul,coordinate,entry_I,smul_eq_mul] at e
    exact e
  rw [pull_linear]
  change H.polyD.restrict (RestrictedLie.polyLinear H.lieBasis (entry K i j)) =
    H.polyD.restrict (RestrictedLie.polyLinear H.lieBasis f) +
      (if i = j then H.polyD.restrict (RestrictedLie.polyLinear H.lieBasis (entry K 0 0)) else 0)
  by_cases hij : i = j
  · rw [ite_eq_left hij,← map_add]
    apply congrArg H.polyD.restrict
    unfold RestrictedLie.polyLinear
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [he,ite_eq_left hij,mul_one,map_add,mul_add]
  rw [ite_eq_right hij,add_zero]
  apply congrArg H.polyD.restrict
  apply congrArg (RestrictedLie.polyLinear H.lieBasis)
  ext x
  rw [he,ite_eq_right hij,mul_zero,add_zero]

/-- The translation action on matrices is addition of tI, over every test ring. -/
theorem sl4_translation (h : AlphaTwoTorsor L.pullCone (z K 0 0))
    {T : Type} [CommRing T] [Algebra K T] (q : (SL4.group K).Cone →ₐ[K] T)
    (t : T) (ht : t^2 = 0) (i j : Fin 4) :
    h.act q t ht (z K i j) = q (z K i j) + if i = j then t else 0 := by
  have hp (a : G.Cone) : h.act q t ht (L.pullCone a) = q (L.pullCone a) :=
    DFunLike.congr_fun (h.over q t ht) a
  rw [z_split L i j,map_add,map_add,hp]
  split
  · rw [h.coord,add_assoc]
  rw [map_zero,map_zero,add_zero,add_zero]

end
end PhaseTwo.ManuscriptLate
