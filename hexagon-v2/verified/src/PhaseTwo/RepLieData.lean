import PhaseTwo.RepRegCone
import CharTwo.LocalResidueModel
import CharTwo.LocalLawCurve

/-!
# Data for an ordinary local model of the restricted nullcone

The two ingredients are a transverse polynomial family with square equation
and a polynomial family of orbit motions. For the latter a scalar factor
allows the toral orbit direction to be represented on all of affine space.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
variable {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {ι : Type} {x : R →ₐ[K] K} {v : ι → tangentSpace x}
    {f g : (R →ₐ[K] K) → V} {df dg : ι → V}

open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {y : G.lie} {hy : G.rsq y = 0}


abbrev orbitImage (y : G.lie) := LinearMap.range (G.model.ad y)

structure LieSlice {y : G.lie} (hy : G.rsq y = 0) (W : Type) [AddCommGroup W] [Module K W] where
  sq : W → W
  lift : W → G.lie
  equation : W → W →ₗ[K] G.lie
  rep : W →ₗ[K] G.lie
  lift_zero : lift 0 = y
  eq_zero : equation 0 = rep
  square : ∀ w, G.rsq (lift w) = equation w (sq w)
  ker : ∀ w, G.model.ad y (rep w) = 0
  disj : ∀ w, rep w ∈ orbitImage y → w = 0
  gen : (G.model.ad y).ker ≤ orbitImage y ⊔ rep.range
  deriv : ∀ {R ι : Type} [CommRing R] [Algebra K R] {x : R →ₐ[K] K}
    {v : ι → tangentSpace x} {z : (R →ₐ[K] K) → W} {dz : ι → W},
    DAt v z dz → z x = 0 → DAt v (fun t => lift (z t)) (fun i => rep (dz i))
  reg : ∀ {R : Type} [CommRing R] [Algebra K R] {z : (R →ₐ[K] K) → W},
    Reg z → ∀ w, Reg (fun t => equation (z t) w)

structure LieMotion (y : G.lie) where
  move : orbitImage y → G.lie → G.lie
  scale : orbitImage y → K
  init : ∀ a, move 0 a = a
  scale_zero : scale 0 = 1
  orbit : ∀ u, ∃ g : G.Point K, ∀ b, move u b = scale u • localAd g b
  deriv : ∀ {R ι : Type} [CommRing R] [Algebra K R] {x : R →ₐ[K] K}
    {v : ι → tangentSpace x} {z : (R →ₐ[K] K) → orbitImage y} {dz : ι → orbitImage y}
    {f : (R →ₐ[K] K) → G.lie} {df : ι → G.lie},
    DAt v z dz → DAt v f df → z x = 0 → f x = y →
    DAt v (fun t => move (z t) (f t)) (fun i => (dz i).val + df i)
  reg : ∀ {R : Type} [CommRing R] [Algebra K R] {z : (R →ₐ[K] K) → orbitImage y},
    Reg z → Reg (fun t => scale (z t))

def squarePair (G : AffineGroup K A) : G.lie →ₗ[K] G.lie →ₗ[K] G.lie where
  toFun a := G.model.proj.comp ((LinearMap.mulLeft K (G.model.incl a)).comp G.model.incl)
  map_add' a b := by
    apply LinearMap.ext
    intro c
    change G.model.proj (G.model.incl (a+b) * G.model.incl c) = _ + _
    rw [map_add,add_mul,map_add]
    rfl
  map_smul' k a := by
    apply LinearMap.ext
    intro c
    change G.model.proj (G.model.incl (k • a) * G.model.incl c) = k • _
    rw [map_smul,smul_mul_assoc,map_smul]
    rfl

theorem squarePair_diag (G : AffineGroup K A) (a : G.lie) :
    squarePair G a a = G.rsq a := G.model_rsq _

theorem squarePair_symm (G : AffineGroup K A) (a b : G.lie) :
    squarePair G a b + squarePair G b a = G.model.ad a b := by
  change G.model.proj (G.model.incl a * G.model.incl b) +
    G.model.proj (G.model.incl b * G.model.incl a) = _
  rw [← map_add,← G.model.incl_ad,G.model.proj_incl]

theorem DAt.rsq {f : (R →ₐ[K] K) → G.lie} {df : ι → G.lie} (h : DAt v f df) :
    DAt v (fun z => G.rsq (f z)) (fun i => G.model.ad (f x) (df i)) := by
  let := G.finite_lie
  exact (h.bilin h (squarePair G)).congr (fun _ => squarePair_diag _ _)
    (fun _ => squarePair_symm _ _ _)

theorem lie_square_sum (G : AffineGroup K A) (a b : G.lie) :
    G.rsq (a+b) = G.rsq a + G.rsq b + G.model.ad a b := by
  simp only [← G.model_rsq,G.model.squareMap_add]

theorem lie_square_smul (G : AffineGroup K A) (c : K) (a : G.lie) :
    G.rsq (c • a) = c^2 • G.rsq a := by
  rw [← G.model_rsq,G.model.squareMap_smul,G.model_rsq]


end PhaseTwo.Rep
