import CharTwo.BarDuality
import CharTwo.BarExtDegree

/-!
# A resolution in rational representations

For a finite affine group scheme the normalized resolution consists of
injective rational representations. The augmentation and the differentials
are equivariant and the sequence is exact. The maps in the total
endomorphism complex are precisely the equivariant maps, in all degrees.
-/

namespace CharTwo.Bar.FiniteGroup
noncomputable section
open scoped TensorProduct
open AffineGroup Resolution

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (G : AffineGroup K A) [Module.Finite K A]

local instance dualFinite : Module.Finite K G.Dual :=
  Module.Finite.of_injective (Dual.equiv G).toLinearMap (Dual.equiv G).injective

local notation "ε" => Dual.augmentation G

/-- The representation corresponding to the trivial module. -/
def trivial : Comodule G (Ground ε) := ofModule G (Ground ε)

theorem trivial_coact (c : Ground ε) : (trivial G).coact c = c ⊗ₜ[K] (1 : A) := by
  apply slice_separates
  intro u
  rw [slice_simple]
  exact ofModule_action G (Dual.ofLin G u) c

/-- The individual terms of the resolution as rational representations. -/
def resolutionTerm (n : ℕ) : Comodule G (term ε n) := ofModule G (term ε n)

theorem term_comodule_injective (n : ℕ) : IsInjective G (resolutionTerm G n) :=
  injective_of_module G (term_injective ε n)

theorem start_intertwines :
    (trivial G).Intertwines (resolutionTerm G 0) ((start ε).restrictScalars K) :=
  equivariant G (start ε)

theorem differential_intertwines (n : ℕ) :
    (resolutionTerm G n).Intertwines (resolutionTerm G (n+1))
      ((differential ε n).restrictScalars K) :=
  equivariant G (differential ε n)

/-- Injectivity, equivariance and exactness of the resolution of the
trivial rational representation. -/
theorem representation_resolution [CharP K 2] :
    (∀ c, (trivial G).coact c = c ⊗ₜ[K] (1 : A)) ∧
    Function.Injective (start ε) ∧
    (trivial G).Intertwines (resolutionTerm G 0) ((start ε).restrictScalars K) ∧
    (∀ n, IsInjective G (resolutionTerm G n)) ∧
    (∀ n, (resolutionTerm G n).Intertwines (resolutionTerm G (n+1))
      ((differential ε n).restrictScalars K)) ∧
    LinearMap.range (start ε) = LinearMap.ker (differential ε 0) ∧
    ∀ n, LinearMap.range (differential ε n) = LinearMap.ker (differential ε (n+1)) :=
  ⟨trivial_coact G, start_injective ε, start_intertwines G,
    term_comodule_injective G, differential_intertwines G, exact_first ε, exact_next ε⟩

/-- The rational representation underlying the direct sum of all terms. -/
def total : Comodule G (I ε) := ofModule G (I ε)

theorem total_inclusion (n : ℕ) :
    (resolutionTerm G n).Intertwines (total G) ((term ε n).subtype.restrictScalars K) :=
  equivariant G _

theorem total_differential :
    (total G).Intertwines (total G) ((δ ε).restrictScalars K) :=
  equivariant G _

/-- All cochains give equivariant maps out of the trivial representation.
Conversely each equivariant map comes uniquely from a cochain. -/
theorem cochains_iff (f : Ground ε →ₗ[K] I ε) :
    (trivial G).Intertwines (total G) f ↔
      ∃! c : C ε, (homEquiv ε c).restrictScalars K = f := by
  rw [trivial, total, equivariant_iff]
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨(homEquiv ε).symm F, by simp, ?_⟩
    intro c hc
    apply (homEquiv ε).injective
    rw [LinearEquiv.apply_symm_apply]
    exact LinearMap.ext fun x => LinearMap.congr_fun hc x
  · rintro ⟨c, hc, _⟩
    exact ⟨_, hc⟩

/-- Every endomorphism used in computing Ext is a rational
representation map, and every such map occurs. -/
theorem endomorphisms_iff (f : Module.End K (I ε)) :
    (total G).Intertwines (total G) f ↔
      ∃! F : E ε, F.restrictScalars K = f := by
  rw [total, equivariant_iff]
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨F, rfl, fun F' h => LinearMap.ext (fun x => LinearMap.congr_fun h x)⟩
  · rintro ⟨F, h, _⟩
    exact ⟨_, h⟩

/-- Equivariant cochain maps are exactly the cycles of the derived
endomorphism computation. -/
theorem chain_maps_iff [CharP K 2] (f : Module.End K (I ε)) :
    (total G).Intertwines (total G) f ∧ (∀ x, δ ε (f x) = f (δ ε x)) ↔
      ∃! F : chainMaps ε, F.val.restrictScalars K = f := by
  rw [endomorphisms_iff]
  constructor
  · rintro ⟨⟨F, rfl, hF⟩, hc⟩
    exact ⟨⟨F, (chainMaps_iff ε F).mpr hc⟩, rfl, fun F' h => Subtype.ext (hF F'.val h)⟩
  · rintro ⟨F, rfl, _⟩
    exact ⟨(endomorphisms_iff G _).mp (equivariant G _), (chainMaps_iff ε _).mp F.property⟩

/-- The homotopy quotient agrees with the quotient by equivariant
homotopies in the category of rational representations. -/
theorem equivariant_homotopy_iff [CharP K 2] (F T : chainMaps ε) :
    homotopyClass ε F = homotopyClass ε T ↔
      ∃ S : Module.End K (I ε), (total G).Intertwines (total G) S ∧
        ∀ x, δ ε (S x) + S (δ ε x) = F.val x - T.val x := by
  rw [class_eq_iff]
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S.restrictScalars K, equivariant G S, fun x => LinearMap.congr_fun hS x⟩
  · rintro ⟨S, he, hS⟩
    obtain ⟨T, rfl, _⟩ := (endomorphisms_iff G S).mp he
    exact ⟨T, LinearMap.ext hS⟩

end
end CharTwo.Bar.FiniteGroup
