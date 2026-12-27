import PhaseTwo.HeightIsogenyLevel
import PhaseTwo.ClausesCentral
import PhaseTwo.HeightFunctor
import CharTwo.IncreasingMap

/-! # Invariance of the intrinsic height under restriction along a central isogeny -/
namespace PhaseTwo.HeightIsogeny
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [Algebra.FiniteType K A] [Algebra.FiniteType K B] {H : AffineGroup K A} {G : AffineGroup K B}
  {π : H.Hom G}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {X : G.AlgebraAction R} {Y : H.AlgebraAction S} {f : R →ₐ[K] S}

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem scalar_along (L : Type) [Field L] [Algebra K L] (π : H.Hom G) (X : G.AlgebraAction R)
    (x : R) :
    ((action L X).alongHom (π.scalarExtension L)).ρ
        (Algebra.TensorProduct.includeRight.toRingHom x) =
      (Scalar.Extends.original K L R).coactionMap A ((X.alongHom π).ρ x) := by
  change Algebra.TensorProduct.map (AlgHom.id L _) (π.scalarExtension L).pull
    ((action L X).ρ _) = (Scalar.Extends.original K L R).coactionMap A
      (Algebra.TensorProduct.map (AlgHom.id K _) π.pull (X.ρ x))
  rw [action_scalar]
  generalize X.ρ x = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b =>
    rw [Scalar.Extends.coactionMap_tmul,Algebra.TensorProduct.map_tmul,
      π.scalarExtension_pull,Algebra.TensorProduct.map_tmul,Scalar.Extends.coactionMap_tmul]
    rfl

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem along_intertwines (hf : Y.Over X π f) :
    (X.alongHom π).rep.Intertwines Y.rep f.toLinearMap := by
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro v x
  rw [AlgebraAction.alongHom_action]
  exact AlgebraAction.over_action.mp hf v x

variable (redH : H.Reductive) (redG : G.Reductive) (hπ : CentralIsogeny π)

include hπ in
theorem invariant (X : G.AlgebraAction R) :
    height redH (X.alongHom π) = height redG X := by
  let L := AlgebraicClosure K
  let p := Clauses.centralIsogeny_scalarExtension L hπ
  obtain ⟨F⟩ := flag_existence L _ (redH.extendField L)
  obtain ⟨d⟩ := F.data_exists (redH.extendField L)
  obtain ⟨u⟩ := (p.pushFlag (redH.extendField L) (redG.extendField L) F).data_exists
    (redG.extendField L)
  apply increasing_ext
  intro m
  apply Submodule.ext
  intro x
  let h := Scalar.Extends.original K L R
  rw [mem_height h (scalar_along L π X) d redH,mem_height h (action_scalar L X) u redG]
  have hh : ((action L X).alongHom (π.scalarExtension L)).Over
      (action L X) (π.scalarExtension L) (AlgHom.id L _) :=
    AlgebraAction.over_id_iff.mpr (fun _ => rfl)
  exact level_iff (redH.extendField L) (redG.extendField L) p d u
    (f := LinearMap.id) (V := (action L X).rep)
    (W := ((action L X).alongHom (π.scalarExtension L)).rep)
    (HeightLevi.over_points hh) Function.injective_id m _

include hπ

theorem preserves (hf : Y.Over X π f) :
    (height redG X).Preserves (height redH Y) f := by
  rw [← invariant redH redG hπ X]
  exact fun _ _ hx => map_height redH (along_intertwines hf) hx

theorem reflect (hf : Y.Over X π f) (hi : Function.Injective f) (m : ℤ) (x : R) :
    f x ∈ (height redH Y).space m ↔ x ∈ (height redG X).space m := by
  rw [← invariant redH redG hπ X]
  exact reflect_height redH (along_intertwines hf) hi

end
end PhaseTwo.HeightIsogeny
