import SpinSplitAmbient
import CharTwo.LocalSmoothGroup
import CharTwo.VertexClosedFunctor

/-!
# The special component and the release's domain tests

First use only the independent ambient group. Its subgroup of field points
tested by idempotents over domains has a reduced closure, defined by Hull.
The all-ring comparison with the full identity component will use a tangent
calculation, so it is not assumed in the construction.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open SO (Index End)
set_option autoImplicit false
set_option maxHeartbeats 780000
variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : AffineGroup K B}

def OnDomains (H : AffineGroup K B) (b : B) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S] [IsDomain S] (x : H.Point S),
    (x.eval b)^2 = x.eval b

theorem OnDomains.comp {b : B} (hb : OnDomains H b) (φ : B →ₐ[K] B) :
    OnDomains H (φ b) := fun S _ _ _ x => hb S ⟨x.eval.comp φ⟩

theorem translated (x y : H.Point K) (b : B) :
    x.eval (H.rightPull y b) = (x*y).eval b := H.regular_right b y x

def component (H : AffineGroup K B) : Subgroup (H.Point K) where
  carrier := {x | ∀ b, OnDomains H b → x.eval b = (1 : H.Point K).eval b}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro x y hx hy b hb
    rw [← translated,hx _ (hb.comp _),translated,one_mul,hy _ hb]
  inv_mem' := by
    intro x hx b hb
    have he := hx _ (hb.comp (H.rightPull x⁻¹))
    rwa [translated,translated,mul_inv_cancel,one_mul,eq_comm] at he

theorem component_hit [IsDomain A] (φ : G.Hom H) (x : G.Point K) :
    φ.point x ∈ component H := by
  intro b hb
  have he : φ.pull b ^ 2 = φ.pull b := hb A (φ.point G.generic)
  have hz : φ.pull b * (φ.pull b - 1) = 0 := by
    rw [mul_sub,← sq,he,mul_one,sub_self]
  rw [← map_one (φ.point (R := K)),Hom.point_eval,Hom.point_eval]
  rcases mul_eq_zero.mp hz with h|h
  · rw [h,map_zero,map_zero]
  rw [sub_eq_zero.mp h,map_one,map_one]

/-- The lift of a morphism from a source with integral coordinate algebra to
the independently defined reduced closure of the special component. -/
def restrict [IsDomain A] [Algebra.FiniteType K A] [IsAlgClosed K] (φ : G.Hom H) :
    G.Hom (Hull.scheme (component H)) where
  pull := Ideal.Quotient.liftₐ _ φ.pull (by
    intro b hb
    apply G.separating_of_reduced
    intro x
    exact (hb _ (component_hit φ x)).trans (map_zero _).symm)
  product := by
    intro S _ _ x y
    apply Hull.point_inj (component H)
    rw [map_mul]
    exact map_mul φ.point x y

theorem restrict_point [IsDomain A] [Algebra.FiniteType K A] [IsAlgClosed K] (φ : G.Hom H)
    (x : G.Point R) :
    (Hull.incl (component H)).point ((restrict φ).point x) = φ.point x := rfl

theorem component_criterion (y : H.Point K) :
    y ∈ ((Hull.incl (component H)).point (R := K)).range ↔ y ∈ component H := by
  rw [Hull.points]
  constructor
  · intro hy b hb
    have hv : b - algebraMap K B ((1 : H.Point K).eval b) ∈ Hull.ideal (component H) := by
      intro x hx
      rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_eq_zero]
      exact hx b hb
    have h := hy _ hv
    rwa [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_eq_zero] at h
  intro hy _ h
  exact h _ hy

theorem domain_value (x : (Hull.scheme (component H)).Point R) (b : B) (hb : OnDomains H b) :
    ((Hull.incl (component H)).point x).eval b = (1 : H.Point R).eval b := by
  have hv : b - algebraMap K B (H.ε b) ∈ Hull.ideal (component H) := by
    intro y hy
    rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_eq_zero]
    exact hy b hb
  have h := Hull.in_subgroup (component H) x _ hv
  rw [map_sub,AlgHom.commutes,sub_eq_zero] at h
  rw [h,Point.one_eval]

variable {n : ℕ} {alt : Bool} [CharP K 2]

theorem domains_iff (p : Poly K n alt) :
    OnDomains (ambient K n alt) (quotient K n alt p) ↔
    ∀ (T : Type) [CommRing T] [Algebra K T] [IsDomain T] (h : End n alt T),
      SO.Orthogonal h → (evalMatrix h p)^2 = evalMatrix h p := by
  constructor
  · intro hp T _ _ _ h hh
    obtain ⟨x,rfl⟩ := (matrix_range (K := K) h).mpr hh
    rw [← quotient_eval]
    exact hp T x
  intro hp T _ _ _ x
  have he := hp T (matrix x) (matrix_orthogonal x)
  rw [← quotient_eval] at he
  exact he

theorem component_iff (x : (ambient K n alt).Point K) :
    x ∈ component (ambient K n alt) ↔ SO.Special (matrix x) := by
  constructor
  · intro hx
    refine ⟨matrix_orthogonal x,fun p hp => ?_⟩
    rw [← map_one (matrix (K := K) (n := n) (alt := alt) (R := K)),
      ← quotient_eval,← quotient_eval]
    exact hx _ ((domains_iff _).mpr hp)
  intro hx b hb
  obtain ⟨p,rfl⟩ := (Ideal.Quotient.mkₐ_surjective K (ideal K n alt)) b
  have h := hx.2 p ((domains_iff p).mp hb)
  rw [← map_one (matrix (K := K) (n := n) (alt := alt) (R := K)),
    ← quotient_eval,← quotient_eval] at h
  exact h

variable (K n alt)

abbrev SpecialCoord := Hull.Coord (component (ambient K n alt))
abbrev special := Hull.scheme (component (ambient K n alt))
abbrev inclusion := Hull.incl (component (ambient K n alt))

theorem special_finite : Algebra.FiniteType K (SpecialCoord K n alt) :=
  let := finite K n alt
  Algebra.FiniteType.of_surjective _ (Hull.onto (component (ambient K n alt)))

variable {K n alt}

def toMatrix : (special K n alt).Point R →* End n alt R :=
  matrix.comp (inclusion K n alt).point

theorem toMatrix_injective :
    Function.Injective (toMatrix (K := K) (R := R) (n := n) (alt := alt)) :=
  matrix_injective.comp (Hull.point_inj _)

theorem field_range (g : End n alt K) :
    (∃ x : (special K n alt).Point K, toMatrix x = g) ↔ SO.Special g := by
  constructor
  · rintro ⟨x,rfl⟩
    exact (component_iff _).mp ((component_criterion _).mp ⟨x,rfl⟩)
  intro hg
  obtain ⟨y,rfl⟩ := (matrix_range (K := K) g).mpr hg.1
  obtain ⟨x,rfl⟩ := (component_criterion _).mpr ((component_iff _).mpr hg)
  exact ⟨x,rfl⟩

end
end PhaseTwo.ManuscriptLate.SpinComparison
