import CharTwo.VertexCommonPoint
import CharTwo.VertexUnipotent
import CharTwo.Reductive

/-!
# Using density without assuming rationality of an abstract character

For an injective pullback into a finite-type algebra, the parametrized
set intersects each of its translates by the common point lemma. A
specialization of a family valued in a closed set remains in that set.
The uniform exponent gives the analogous assertion for elements of
two-power order.
-/

noncomputable section
namespace CharTwo.Vertex

open AffineGroup
set_option autoImplicit false

variable {K A C I : Type} [Field K] [CommRing A] [Algebra K A] [CommRing C] [Algebra K C]
    {G : AffineGroup K A}

theorem translate_injective {z : G.Point C} (hz : Function.Injective z.eval) (g : G.Point K) :
    Function.Injective (base C g * z).eval := by
  have he (a : A) : (base C g * z).eval a = z.eval (G.regularL g⁻¹ a) := by
    change _ = (Point.extend z.eval ((base A g⁻¹)⁻¹ * G.generic)).eval a
    rw [map_mul,map_inv,extend_base,base_inv,inv_inv,extend_generic]
  intro a b h
  rw [he,he] at h
  have e := congrArg (G.regularL g) (hz h)
  rwa [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,
    one_apply_eq_self,one_apply_eq_self] at e

theorem common_translate [IsDomain A] [IsAlgClosed K] [Algebra.FiniteType K C]
    {z : G.Point C} (hz : Function.Injective z.eval) (g : G.Point K) :
    ∃ u v : C →ₐ[K] K, Point.extend u z = g * Point.extend v z := by
  obtain ⟨u,v,he⟩ := common_point _ _ hz (translate_injective hz g)
  have h : Point.extend u z = Point.extend v (base C g * z) := Point.ext he
  have hb : base K g = g := Point.ext (AlgHom.ext fun _ => Algebra.algebraMap_self_apply _)
  rw [map_mul,extend_base,hb] at h
  exact ⟨u,v,h⟩

theorem dense_character [IsDomain A] [IsAlgClosed K] [Algebra.FiniteType K C]
    {z : G.Point C} (hz : Function.Injective z.eval) (χ : G.Point K →* K)
    (h : ∀ f : C →ₐ[K] K, χ (Point.extend f z) = 1) (g : G.Point K) : χ g = 1 := by
  obtain ⟨u,v,he⟩ := common_translate hz g
  have hh := congrArg χ he
  rwa [h,map_mul,h,mul_one,eq_comm] at hh

namespace Family

/-- Evaluation of a family of points on a common coordinate algebra. -/
def pull (x : I → G.Point K) : A →ₐ[K] I → K := AlgHom.pi fun i => (x i).eval

variable {S : Subalgebra K (I → K)}

def eval (S : Subalgebra K (I → K)) (i : I) : S →ₐ[K] K :=
  (Pi.evalAlgHom K (fun _ : I => K) i).comp S.val

def lift (x : I → G.Point K) (hx : (pull x).range ≤ S) : G.Point S :=
  ⟨(pull x).codRestrict S (fun a => hx ⟨a,rfl⟩)⟩

theorem eval_lift (x : I → G.Point K) (hx : (pull x).range ≤ S) (i : I) :
    Point.extend (eval S i) (lift x hx) = x i := rfl

theorem ext {x y : G.Point S} (h : ∀ i, Point.extend (eval S i) x = Point.extend (eval S i) y) :
    x = y := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  apply Subtype.ext
  exact funext fun i => congrArg (fun t : G.Point K => t.eval a) (h i)

theorem closed {Z : Set (G.Point K)} (hZ : G.Closed Z) {x : G.Point S}
    (h : ∀ i, Point.extend (eval S i) x ∈ Z) (f : S →ₐ[K] K) : Point.extend f x ∈ Z := by
  by_contra hn
  obtain ⟨g,⟨n,a,c,hg⟩,hne,hz⟩ := hZ _ hn
  let z := ∑ k, c k • x.eval (a k)
  have he (p : S →ₐ[K] K) : g (Point.extend p x) = p z := by
    rw [hg]
    simp only [z,map_sum,map_smul,smul_eq_mul,Point.extend_eval]
  have h0 : z = 0 := by
    apply Subtype.ext
    funext i
    change eval S i z = 0
    rw [← he]
    exact hz _ (h i)
  exact hne (by rw [he,h0,map_zero])

theorem unipotent [CharP K 2] [Algebra.FiniteType K A] {x : G.Point S}
    (h : ∀ i, ∃ k : ℕ, Point.extend (eval S i) x ^ (2^k : ℕ) = 1) (f : S →ₐ[K] K) :
    ∃ k : ℕ, Point.extend f x ^ (2^k : ℕ) = 1 := by
  obtain ⟨n,hn⟩ := unipotent_exponent G
  have hp : x ^ (2^n : ℕ) = 1 := by
    apply ext
    intro i
    rw [map_pow,map_one]
    exact hn _ (h i)
  exact ⟨n,by rw [← map_pow,hp,map_one]⟩

end Family
end CharTwo.Vertex
