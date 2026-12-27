import PhaseTwo.HeightConjugate
import CharTwo.SymbolSchemeTorus
import CharTwo.VertexMatrixConeBase
import CharTwo.SymbolIndexRoots
import CharTwo.TowerGroup

/-! # A torus chart and the conjugation map under field extension -/

noncomputable section
namespace PhaseTwo.HeightConjugate
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ} {T : G.Torus r} {F : G.Flag} {d : F.Data}
    {L : Type} [Field L] [Algebra K L]

variable (L)

def extendPoint (x : G.Point K) : (G.extendField L).Point L :=
  (G.restrictPoint L L).symm (base L x)

theorem extendPoint_eq (x : G.Point K) :
    G.restrictPoint L L (extendPoint L x) = base L x :=
  (G.restrictPoint L L).apply_symm_apply _

theorem extendPoint_inv (x : G.Point K) : extendPoint L x⁻¹ = (extendPoint L x)⁻¹ := by
  rw [extendPoint,base_inv,map_inv]
  rfl

def extendUnits (x : Kˣ) : Lˣ := Units.map (algebraMap K L).toMonoidHom x
def extendTorusPoint (t : TorusPoints K r) : TorusPoints L r := fun i => extendUnits L (t i)

theorem extend_character (a : Lattice r) (t : TorusPoints K r) :
    character a (extendTorusPoint L t) = extendUnits L (character a t) := by
  rw [character,extendUnits,character,map_prod]
  exact Finset.prod_congr rfl fun i _ =>
    (map_zpow (Units.map (algebraMap K L).toMonoidHom) (t i) (a i)).symm

theorem extend_cocharacter (a : Lattice r) (t : Kˣ) :
    extendTorusPoint L (cocharacter a t) = cocharacter a (extendUnits L t) :=
  funext fun i => map_zpow (Units.map (algebraMap K L).toMonoidHom) t (a i)

def scalar (f : G.SplitMap r) : (G.extendField L).SplitMap r where
  hom S _ _ := by
    let := Algebra.compHom S (algebraMap K L)
    let := IsScalarTower.of_compHom K L S
    exact (G.restrictPoint L S).symm.toMonoidHom.comp (f.hom S)
  natural := by
    intro R S _ _ _ _ p t
    let := Algebra.compHom R (algebraMap K L)
    let := Algebra.compHom S (algebraMap K L)
    let := IsScalarTower.of_compHom K L R
    let := IsScalarTower.of_compHom K L S
    apply (G.restrictPoint L S).injective
    change G.restrictPoint L S (Point.extend p ((G.restrictPoint L R).symm (f.hom R t))) =
      G.restrictPoint L S ((G.restrictPoint L S).symm (f.hom S _))
    rw [G.restrictPoint_natural,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
    exact f.natural (p.restrictScalars K) t

theorem scalar_closed {f : G.SplitMap r} (hf : f.ClosedImmersion) :
    (scalar L f).ClosedImmersion := by
  obtain ⟨hi,I,hI⟩ := hf
  refine ⟨fun S _ _ => ?_,I.map (Scalar.incl K L A),fun S _ _ x => ?_⟩
  · let := Algebra.compHom S (algebraMap K L)
    let := IsScalarTower.of_compHom K L S
    exact (G.restrictPoint L S).symm.injective.comp (hi S)
  let := Algebra.compHom S (algebraMap K L)
  let := IsScalarTower.of_compHom K L S
  rw [Ideal.map_le_iff_le_comap]
  change _ ↔ I ≤ RingHom.ker (G.restrictPoint L S x).eval.toRingHom
  rw [← hI]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,((G.restrictPoint L S).apply_symm_apply (f.hom S t)).symm⟩
  rintro ⟨t,ht⟩
  refine ⟨t,?_⟩
  change (G.restrictPoint L S).symm (f.hom S t) = x
  rw [ht,MulEquiv.symm_apply_apply]

theorem scalar_restrict (f : G.SplitMap r) {S : Type} [CommRing S] [α : Algebra K S]
    [Algebra L S] [IsScalarTower K L S] (t : Fin r → Sˣ) :
    G.restrictPoint L S ((scalar L f).hom S t) = f.hom S t := by
  have he : α = Algebra.compHom S (algebraMap K L) :=
    Algebra.algebra_ext _ _ fun c => IsScalarTower.algebraMap_apply K L S c
  subst α
  let := Algebra.compHom S (algebraMap K L)
  let := IsScalarTower.of_compHom K L S
  exact (G.restrictPoint L S).apply_symm_apply (f.hom S t)

section
variable [Infinite K]

def scalar_torus (T : G.Torus r) : (G.extendField L).Torus r :=
  (scalar_closed L T.splitMap_closed).torus

theorem scalar_ground (T : G.Torus r) (t : TorusPoints L r) :
    G.restrictPoint L L ((scalar_torus L T).τ t) = T.splitMap.hom L t := by
  exact scalar_restrict L T.splitMap t

theorem scalar_base (T : G.Torus r) (t : TorusPoints K r) :
    base L (T.τ t) =
      G.restrictPoint L L ((scalar_torus L T).τ
        (fun i => Units.map (algebraMap K L).toMonoidHom (t i))) := by
  rw [scalar_ground,← T.splitMap_ground]
  exact T.splitMap.natural (Algebra.ofId K L) t

end


variable [Infinite K]

theorem extend_chart (T : G.Torus r) (t : TorusPoints K r) :
    (scalar_torus L T).τ (extendTorusPoint L t) = extendPoint L (T.τ t) := by
  apply (G.restrictPoint L L).injective
  rw [extendPoint_eq]
  exact (scalar_base L T t).symm

omit [Infinite K] in
theorem conjugate_extend (sep : (G.extendField L).separating) (x : G.Point K) (a : A) :
    (conjugate (extendPoint L x)).pull ((1 : L) ⊗ₜ[K] a) =
      (1 : L) ⊗ₜ[K] (conjugate x).pull a := by
  apply sep
  intro z
  rw [← Hom.point_eval,conjugate_at,← G.restrictPoint_eval,← G.restrictPoint_eval,
    ← Hom.point_eval,conjugate_point,map_mul,map_mul,map_inv,extendPoint_eq]

end PhaseTwo.HeightConjugate
end
