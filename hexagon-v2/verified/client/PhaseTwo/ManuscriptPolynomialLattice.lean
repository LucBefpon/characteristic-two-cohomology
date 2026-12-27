import PhaseTwo.ManuscriptLateBlocksFactor
import PhaseTwo.ManuscriptOrbitSmoothTorus

/-!
# Half roots split off the full character lattice of the central torus
-/
namespace PhaseTwo.ManuscriptPolynomial
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.DerivedCover PhaseTwo.Derived PhaseTwo.Rep
open CharTwo.Vertex CharTwo.AstraSprint.Levi CharTwo.Extension.FaceData
open PhaseTwo.ManuscriptOrbit.Smooth PhaseTwo.ManuscriptLate.Blocks
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {L : AffineGroup K B} {M : AffineGroup K C}
    {ι : L.Hom G} {κ : M.Hom G} {F : G.Flag} {d : F.Data} {r n : ℕ}

structure Complement (d : F.Data) (r : ℕ) where
  p : F.P →ₗ[ℤ] Lattice r
  s : Lattice r →ₗ[ℤ] F.P
  annul : ∀ i : Node d, p i.val = 0
  rs : ∀ b, restriction d (s b) = 0
  right : ∀ b, p (s b) = b
  left : ∀ a, restriction d a = 0 → s (p a) = a

def Isolated (d : F.Data) : Prop := ∀ i j : Node d, i ≠ j → cartan d i j = 0

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem split_lattice (red : G.Reductive) (h : RootsEven d) :
    Function.Surjective (restriction d) ∧ Isolated d ∧ ∃ r, Nonempty (Complement d r) := by
  choose u hu using fun i : ↥d.roots => h i.val i.property
  let v (i : Node d) := u ⟨i.val,node_root i⟩
  have hv (i : Node d) : i.val = (2 : ℤ) • v i := hu ⟨i.val,node_root i⟩
  have hp (i j : Node d) : restriction d (v i) j = if i = j then 1 else 0 := by
    have he := half_pair (root_structure K G red F d).1.support.signed (h.orthogonal red)
      hu ⟨i.val,node_root i⟩ ⟨j.val,node_root j⟩
    simp only [Subtype.mk.injEq,Subtype.val_inj] at he
    exact he
  let l : (Node d → ℤ) →ₗ[ℤ] F.P :=
    { toFun := fun a => ∑ i, a i • v i
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }
  have hl (a) : restriction d (l a) = a := by
    funext j
    change restriction d (∑ i, a i • v i) j = a j
    rw [map_sum,Finset.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [map_smul,Pi.smul_apply,hp,ite_eq_left rfl,smul_eq_mul,mul_one]
    intro i _ hij
    rw [map_smul,Pi.smul_apply,hp,ite_eq_right hij,smul_zero]
  refine ⟨fun a => ⟨l a,hl a⟩,?_,?_⟩
  · intro i j hij
    change restriction d i.val j = 0
    rw [hv,map_smul,Pi.smul_apply,hp,ite_eq_right hij,smul_zero]
  let q := LinearMap.ker (restriction d)
  let e : q ≃ₗ[ℤ] Lattice (Module.finrank ℤ q) := (Module.finBasis ℤ q).equivFun
  let t : F.P →ₗ[ℤ] q := (LinearMap.id - l.comp (restriction d)).codRestrict q (by
    intro a
    change restriction d (a - l (restriction d a)) = 0
    rw [map_sub,hl,sub_self])
  have ht (a) (ha : restriction d a = 0) : (t a).val = a := by
    change a - l (restriction d a) = a
    rw [ha,map_zero,sub_zero]
  refine ⟨_,⟨⟨e.toLinearMap.comp t,q.subtype.comp e.symm.toLinearMap,?_,?_,?_,?_⟩⟩⟩
  · intro i
    have hi : l (restriction d (v i)) = v i := by
      change ∑ j, restriction d (v i) j • v j = v i
      simp [hp]
    have hz : t (v i) = 0 := Subtype.ext (show v i - l (restriction d (v i)) = 0 by rw [hi,sub_self])
    change e (t i.val) = 0
    rw [hv,map_smul,hz,smul_zero,map_zero]
  · intro b
    exact (e.symm b).property
  · intro b
    change e (t (e.symm b).val) = b
    rw [show t (e.symm b).val = e.symm b from Subtype.ext (ht _ (e.symm b).property),
      e.apply_symm_apply]
  intro a ha
  change (e.symm (e (t a))).val = a
  rw [e.symm_apply_apply,ht a ha]

end
end PhaseTwo.ManuscriptPolynomial
