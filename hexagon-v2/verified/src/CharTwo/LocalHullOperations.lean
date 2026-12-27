import CharTwo.LocalGeometricGroup
import CharTwo.SymbolCommonTranslate
import CharTwo.VertexUnipotent

/-!
# Rational points of reduced closures

The hull is the smallest Zariski closed subgroup containing the
original one. It preserves connectedness, normality and unipotence.
A connected subgroup parametrized by a finite type affine scheme
is closed, by the common translate argument.
-/
namespace CharTwo.AffineGroup.Hull
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} (H : Subgroup (G.Point K))

def closure : Subgroup (G.Point K) where
  carrier := {x | InSubgroup H x}
  one_mem' := InSubgroup.one H K
  mul_mem' := InSubgroup.mul
  inv_mem' := InSubgroup.inv

theorem mem (x : G.Point K) : x ∈ closure H ↔ ∀ a, (∀ z ∈ H, z.eval a = 0) → x.eval a = 0 :=
  Iff.rfl

theorem le : H ≤ closure H := fun _ hx _ ha => ha _ hx

theorem closed : G.Closed (closure H : Set (G.Point K)) :=
  SubgroupVariety.closed_zeros (ideal H : Set A)

theorem dense {a : A} : (∀ z ∈ H, z.eval a = 0) ↔ ∀ z ∈ closure H, z.eval a = 0 :=
  ⟨fun h _ hz => hz a h,fun h _ hz => h _ (le H hz)⟩

theorem subset {V : Set (G.Point K)} (hv : G.Closed V) (hs : (H : Set (G.Point K)) ⊆ V) :
    (closure H : Set (G.Point K)) ⊆ V :=
  fun _ hx => hv.test fun a ha => hx a (fun _ hz => ha _ (hs hz))

theorem eq (h : G.Closed (H : Set (G.Point K))) : closure H = H :=
  le_antisymm (subset H h (Set.Subset.refl _)) (le H)

theorem lie : subgroupLie (closure H) = subgroupLie H := by
  ext v
  change (∀ a, (∀ z ∈ closure H, z.eval a = 0) → _) ↔ _
  simp only [← dense H]
  rfl

theorem connected (hc : G.Connected (H : Set (G.Point K))) :
    G.Connected (closure H : Set (G.Point K)) := by
  refine ⟨⟨1,(closure H).one_mem⟩,?_⟩
  intro U V hu hv h₁ h₂
  apply Or.imp (subset H hu) (subset H hv)
  apply hc.2 U V hu hv ((show (H : Set (G.Point K)) ⊆ _ from le H).trans h₁)
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨⟨hx,hx'⟩,hx''⟩
  have he : x ∈ (closure H : Set (G.Point K)) ∩ U ∩ V := ⟨⟨le H hx,hx'⟩,hx''⟩
  exact Set.notMem_empty _ (h₂ ▸ he)

theorem normal (hn : H.Normal) : (closure H).Normal := by
  constructor
  intro x hx g
  rw [show g*x*g⁻¹ = (conjugate g⁻¹).point x by rw [conjugate_at,inv_inv]]
  apply subset H ((closed H).pull (conjugate g⁻¹)) _ hx
  intro y hy
  change (conjugate g⁻¹).point y ∈ closure H
  rw [conjugate_at,inv_inv]
  exact le H (hn.conj_mem _ hy _)

variable [Algebra.FiniteType K A]

theorem unipotent [CharP K 2] (h : G.Unipotent H) : G.Unipotent (closure H) := by
  obtain ⟨n,hn⟩ := Vertex.unipotent_exponent G
  intro x hx
  refine ⟨n,Point.ext (AlgHom.ext fun a => ?_)⟩
  have he (x : G.Point K) :
      x.eval ((G.generic^(2^n : ℕ)).eval a - (1 : G.Point A).eval a) =
        (x^(2^n : ℕ)).eval a - (1 : G.Point K).eval a := by
    rw [map_sub,← Point.extend_eval,← Point.extend_eval,map_pow,map_one,extend_generic]
  apply sub_eq_zero.mp
  rw [← he]
  apply hx
  intro y hy
  rw [he,hn y (h _ hy),sub_self]

theorem closed_of_parametrized [IsAlgClosed K] (hc : G.Connected (H : Set (G.Point K)))
    (hp : Parametrized (H : Set (G.Point K))) : G.Closed (H : Set (G.Point K)) := by
  suffices closure H = H from this ▸ closed H
  apply le_antisymm _ (le H)
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := hp.translate (connected H hc) (fun _ => dense H) hx
  exact (H.mul_mem_cancel_right hz).mp hy

end
end CharTwo.AffineGroup.Hull
