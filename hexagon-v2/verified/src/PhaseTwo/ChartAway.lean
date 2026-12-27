import PhaseTwo.ChartPoly
import PhaseTwo.RepJetReduced
import PhaseTwo.MultiplicityLocalJets
import ExtensionA204.IntegrationDischarge

/-!
# Restricting a product chart along a locally closed immersion

The source subvariety may be presented on a principal open of the
ambient chart. Only its coordinate functions and the inverse of a single
element are needed to test the lifting property on reductions.
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open CharTwo.ExtensionA204.IntegrationDischarge
variable {S C : Type} [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]

abbrev loc (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (t : S) :=
  IsScalarTower.toAlgHom K S (Localization.Away t)

theorem loc_unit (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (t : S) :
    IsUnit (loc K t t) := IsLocalization.Away.algebraMap_isUnit _

theorem loc_type (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S]
    [Algebra.FiniteType K S] (t : S) : Algebra.FiniteType K (Localization.Away t) :=
  Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K S) (OrbitOpen.away_finiteType t)

variable {t : S} {y : S →ₐ[K] R}

theorem loc_eval (h : IsUnit (y t)) : (awayLiftAlgHom y h).comp (loc K t) = y :=
  AlgHom.ext (awayLiftAlgHom_algebraMap y h)

theorem loc_ext {f g : Localization.Away t →ₐ[K] R}
    (h : f.comp (loc K t) = g.comp (loc K t)) : f = g := by
  apply AlgHom.ext
  intro x
  obtain ⟨⟨a,⟨_,⟨k,rfl⟩⟩⟩,he⟩ := IsLocalization.surj (Submonoid.powers t) x
  have hu : IsUnit (f (loc K t (t^k))) := by rw [map_pow]; exact ((loc_unit K t).pow _).map f
  apply hu.mul_right_cancel
  have h' (a : S) : f (loc K t a) = g (loc K t a) := DFunLike.congr_fun h a
  change x * loc K t (t^k) = loc K t a at he
  rw [← map_mul,he,h',h',← map_mul,he]

theorem loc_jet (u : Localization.Away t →ₐ[K] K) : JetAt (loc K t) u := by
  intro D _ _ z hz a ha
  have ht : IsUnit (a t) := unit_from_residue hz (by
    change (z.comp a) t ≠ 0
    rw [ha]
    exact ((loc_unit K t).map u).ne_zero)
  refine ⟨awayLiftAlgHom a ht,⟨loc_ext ?_,loc_eval ht⟩,fun _ h => loc_ext (h.2.trans (loc_eval ht).symm)⟩
  rw [AlgHom.comp_assoc,loc_eval,ha]

def Covers (g : S →ₐ[K] B) (t : S) : Prop :=
  IsUnit (g t) ∧ ∀ b : B, ∃ (a : S) (n : ℕ), b * g (t^n) = g a

theorem covers_of_range {d : C} {g : S →ₐ[K] Localization.Away d}
    (hd : g t = loc K d d) (h : (loc K d).range ≤ g.range) : Covers g t := by
  refine ⟨by rw [hd];exact loc_unit K d,fun b => ?_⟩
  obtain ⟨⟨a,⟨_,⟨k,rfl⟩⟩⟩,he⟩ := IsLocalization.surj (Submonoid.powers d) b
  obtain ⟨x,hx⟩ := h (show loc K d a ∈ (loc K d).range from ⟨a,rfl⟩)
  exact ⟨x,k,by rw [map_pow,hd,← map_pow]; exact he.trans hx.symm⟩

theorem Covers.surj {g : S →ₐ[K] B} (h : Covers g t) :
    Function.Surjective (awayLiftAlgHom g h.1) := by
  intro b
  obtain ⟨a,n,he⟩ := h.2 b
  have hu : IsUnit (loc K t (t^n)) := by rw [map_pow]; exact (loc_unit K t).pow n
  let x := (↑hu.unit⁻¹ : Localization.Away t) * loc K t a
  have hx' : loc K t (t^n) * x = loc K t a := by
    rw [show x = _ from rfl,← mul_assoc,hu.mul_val_inv,one_mul]
  refine ⟨x,?_⟩
  apply (show IsUnit (g (t^n)) by rw [map_pow]; exact h.1.pow n).mul_left_cancel
  rw [mul_comm _ b,he]
  have hz (a : S) : awayLiftAlgHom g h.1 (loc K t a) = g a := DFunLike.congr_fun (loc_eval h.1) a
  rw [← hz (t^n),← map_mul,hx',hz]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [IsReduced A] [Algebra.FiniteType K S]
    {f : R →ₐ[K] S} {p : R →ₐ[K] A} {g : S →ₐ[K] B}
    {φ : A →ₐ[K] B} {u : B →ₐ[K] K}

theorem jet_along (hf : JetAt f (u.comp g)) (he : g.comp f = φ.comp p)
    (hp : Function.Surjective p) (hg : Covers g t)
    {s : S} (hs : (u.comp g) s ≠ 0)
    (hh : ∀ (v : S →ₐ[K] K) (w : A →ₐ[K] K), v s ≠ 0 → v t ≠ 0 → v.comp f = w.comp p →
      ∃ z : B →ₐ[K] K, z.comp g = v) : JetAt φ u := by
  let := loc_type K t
  let e := awayLiftAlgHom g hg.1
  have he' : e.comp (loc K t) = g := loc_eval hg.1
  have h' : JetAt ((loc K t).comp f) (u.comp e) :=
    (loc_jet _).comp (by rwa [AlgHom.comp_assoc,he'])
  refine jet_reduced_open (p := p) (q := e) (φ := φ) (u := u) h' ?_ hp hg.surj
    (t := loc K t s) ?_ ?_
  · rw [← AlgHom.comp_assoc,he',he]
  · change ((u.comp e).comp (loc K t)) s ≠ 0
    rwa [AlgHom.comp_assoc,he']
  intro v w hv hw
  obtain ⟨z,hz⟩ := hh (v.comp (loc K t)) w hv ((loc_unit K t).map v).ne_zero
    (by rwa [AlgHom.comp_assoc])
  exact ⟨z,loc_ext (by rw [AlgHom.comp_assoc,he',hz])⟩

end
end PhaseTwo.Chart
