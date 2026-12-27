import PhaseTwo.ManuscriptDegreesPull
import PhaseTwo.ManuscriptDegreesProjection

/-! # Self-duality of every untwisted cohomology character -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

namespace Opposition
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra
open CharTwo.Extension.WeylInvolutions hiding rootVec rootVec_of_pos rootVec_of_neg
open CharTwo.Extension.Rigidity
open CharTwo.Extension2C.ParabolicNonzeroWeights
open PhaseTwo.Manuscript.Parabolic

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open Rational
variable (red : G.Reductive) (hp : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (hd : d.NoDouble) (hu : Coherent p)

def act : Module.End K (Untwist K G.H) where
  toFun x := Untwist.of K G.H (pullClass hp ht hd hu (Untwist.val x))
  map_add' x y := by
    apply (Untwist.of K G.H).symm.injective
    exact map_add (pullClass hp ht hd hu) (Untwist.val x) (Untwist.val y)
  map_smul' c x := by
    apply (Untwist.of K G.H).symm.injective
    change pullClass hp ht hd hu (Untwist.val (c • x)) =
      Untwist.val (c • Untwist.of K G.H (pullClass hp ht hd hu (Untwist.val x)))
    rw [Untwist.val_smul,Untwist.val_smul,Untwist.val_of,map_smul]

theorem torus (t : TorusPoints K F.rank) (x : Untwist K G.H) :
    act hp ht hd hu ((G.cupUntwist red.smooth).rep.onPoints (F.T.τ t) x) =
      (G.cupUntwist red.smooth).rep.onPoints (F.T.τ (t⁻¹)) (act hp ht hd hu x) := by
  rw [AlgebraAction.act_rep,AlgebraAction.act_rep]
  unfold cupUntwist
  rw [AlgebraAction.untwist_act,AlgebraAction.untwist_act]
  exact congrArg (Untwist.of K G.H) (class_torus hp ht hd hu t (Untwist.val x))

theorem act_part {q : ℕ} {x : Untwist K G.H} (hx : x ∈ part red d q a) :
    act hp ht hd hu x ∈ part red d q (-a) := by
  refine ⟨?_,?_⟩
  · have h := hx.1
    rw [untwistGrading_nat] at h ⊢
    exact class_degree hp ht hd hu h
  apply (d.weights.mem_eig _).mpr
  rintro _ ⟨t,rfl⟩
  have h := (d.weights.mem_eig _).mp hx.2 (F.T.τ (t⁻¹)) ⟨t⁻¹,rfl⟩
  have hm := congrArg (act hp ht hd hu) h
  rw [torus red hp ht hd hu,inv_inv,map_smul] at hm
  exact hm.trans (congrArg (· • _) (by
    change F.T.χ a (F.T.τ (t⁻¹)) = F.T.χ (-a) (F.T.τ t)
    rw [F.T.χ_apply,F.T.χ_apply,character_inv,character_neg]))

theorem self_dual (d : F.Data) (q : ℕ) (a : F.P) :
    (d.cupChar red q).coeff a = (d.cupChar red q).coeff (-a) := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  obtain ⟨p,hp,hu⟩ := coherent rank hd
  let ht := rank.central
  have hn (b : F.P) : Module.finrank K (part red d q b) ≤ Module.finrank K (part red d q (-b)) := by
    let := finite_part red d q b
    let := finite_part red d q (-b)
    let m : part red d q b →ₗ[K] part red d q (-b) :=
      ((act hp ht hd hu).domRestrict (part red d q b)).codRestrict (part red d q (-b))
        (fun y => act_part red hp ht hd hu y.property)
    have h (x : Untwist K G.H) : act hp ht hd hu (act hp ht hd hu x) = x :=
      congrArg (Untwist.of K G.H) (class_involution hp ht hd hu (Untwist.val x))
    apply LinearMap.finrank_le_finrank_of_injective (f := m)
    intro x y he
    have he' : act hp ht hd hu x.val = act hp ht hd hu y.val := congrArg Subtype.val he
    exact Subtype.ext ((h x.val).symm.trans ((congrArg (act hp ht hd hu) he').trans (h y.val)))
  have hr := hn (-a)
  rw [neg_neg] at hr
  rw [cupChar_coeff,cupChar_coeff,←nat_part,←nat_part,le_antisymm (hn a) hr]


end Opposition

end
end PhaseTwo.ManuscriptDegrees
