import PhaseTwo.ManuscriptLineAll
import PhaseTwo.UpperFieldPairCharacter
import CharTwo.SymbolSchemeTests

/-!
# Ground characters as actual morphisms into the rank-one split torus

This comparison is on the full functor of points. The multiplicative
group on morphisms is scoped, and its operation is verified pointwise.
The connected kernel is unchanged by postcomposition with a closed
immersion, including when it is nonreduced.
-/
noncomputable section
namespace SpringerCharacterModel
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo _root_.PhaseTwo.ManuscriptPicard.Unipotent
open scoped Classical PhaseTwo.ManuscriptPicard.Unipotent
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A B C S R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing S] [Algebra K S] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {H : AffineGroup K B} {Y : AffineGroup K C}
    {j : H.Hom G} {ρ : Y.Hom H}

def units (K S : Type) [Field K] [CommRing S] [Algebra K S] :
    (splitTorus K 1).Point S ≃* Sˣ where
  toFun x := (UpperField.component K (0 : Fin 1)).hom S x
  invFun u := ((torusCoordinates K 1).points S).symm (fun _ => u)
  left_inv x := by
    refine ((torusCoordinates K 1).points S).symm_apply_eq.mpr ?_
    exact funext (fun i => congrArg (fun k => ((torusCoordinates K 1).points S x) k)
      (Subsingleton.elim (0 : Fin 1) i))
  right_inv u := congrFun (((torusCoordinates K 1).points S).apply_symm_apply (fun _ => u)) 0
  map_mul' x y := map_mul _ _ _

theorem units_natural (f : S →ₐ[K] R) (x : (splitTorus K 1).Point S) :
    units K R (Point.extend f x) = Units.map f.toRingHom.toMonoidHom (units K S x) :=
  (UpperField.component K (0 : Fin 1)).natural f x

def read (f : G.Hom (splitTorus K 1)) : G.NaturalCharacter :=
  (UpperField.component K (0 : Fin 1)).pullback f

theorem read_bijective (G : AffineGroup K A) :
    Function.Bijective (read (G := G)) := by
  constructor
  · intro f g h
    apply Hom.generic_ext
    apply (units K A).injective
    exact congrArg (fun χ : G.NaturalCharacter => χ.hom A G.generic) h
  intro χ
  let F (S : Type) [CommRing S] [Algebra K S] : G.Point S →* (splitTorus K 1).Point S :=
    (units K S).symm.toMonoidHom.comp (χ.hom S)
  have h (S : Type) [CommRing S] [Algebra K S] (x : G.Point S) :
      units K S (F S x) = χ.hom S x := (units K S).apply_symm_apply _
  obtain ⟨f,hf,_⟩ := Hom.represent_natural F (by
    intro R T _ _ _ _ p x
    apply (units K T).injective
    rw [units_natural,h,h,χ.natural])
  refine ⟨f,NaturalCharacter.ext (fun S _ _ x => ?_)⟩
  change units K S (f.point x) = _
  rw [hf,h]

def readEquiv (G : AffineGroup K A) :
    G.Hom (splitTorus K 1) ≃ G.NaturalCharacter := Equiv.ofBijective read (read_bijective G)

scoped instance morphismGroup (G : AffineGroup K A) : CommGroup (G.Hom (splitTorus K 1)) :=
  (readEquiv G).commGroup

def characters (G : AffineGroup K A) :
    G.NaturalCharacter ≃* G.Hom (splitTorus K 1) := (readEquiv G).mulEquiv.symm

theorem evaluate (χ : G.NaturalCharacter) (x : G.Point S) :
    units K S ((characters G χ).point x) = χ.hom S x :=
  congrArg (fun η : G.NaturalCharacter => η.hom S x) ((readEquiv G).apply_symm_apply χ)

theorem point_mul (f g : G.Hom (splitTorus K 1)) (x : G.Point S) :
    (f*g).point x = f.point x * g.point x := by
  apply (units K S).injective
  rw [map_mul]
  change ((readEquiv G).mulEquiv (f*g)).hom S x =
    ((readEquiv G).mulEquiv f).hom S x * ((readEquiv G).mulEquiv g).hom S x
  rw [map_mul,natural_mul_eval]

def transport (e : G.Isomorphism H) : G.NaturalCharacter ≃* H.NaturalCharacter where
  toFun χ := χ.pullback e.inv
  invFun χ := χ.pullback e.hom
  left_inv χ := NaturalCharacter.ext fun T _ _ x =>
    congrArg (fun f : G.Hom G => χ.hom T (f.point x)) e.left
  right_inv χ := NaturalCharacter.ext fun T _ _ x =>
    congrArg (fun f : H.Hom H => χ.hom T (f.point x)) e.right
  map_mul' χ ψ := NaturalCharacter.ext fun T _ _ x => by
    change (χ*ψ).hom T (e.inv.point x) = (χ.pullback e.inv * ψ.pullback e.inv).hom T x
    rw [natural_mul_eval,natural_mul_eval]
    rfl

theorem kernel_iso (hj : j.ClosedImmersion) (hf : (j.comp ρ).pull.toRingHom.Finite)
    (hr : ρ.pull.toRingHom.Finite) :
    ∃ e : (connected (j.comp ρ) hf).scheme.Isomorphism (connected ρ hr).scheme,
      (inclusion ρ hr).comp e.hom = inclusion (j.comp ρ) hf := by
  obtain ⟨u,v,h,_,hl,hr⟩ := (inclusion_closed hf).unique_of_range (inclusion_closed hr) (by
    intro T _ _
    apply Subgroup.ext
    intro x
    rw [inclusion_range,inclusion_range]
    apply and_congr_left
    intro _
    change j.point (ρ.point x) = 1 ↔ ρ.point x = 1
    exact ⟨fun e => hj.injective (e.trans (map_one _).symm),fun e => by rw [e,map_one]⟩)
  exact ⟨⟨u,v,hl,hr⟩,h⟩

#print axioms characters
#print axioms evaluate
#print axioms point_mul
#print axioms transport
#print axioms kernel_iso
end SpringerCharacterModel
