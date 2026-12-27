import CharTwo.SymbolPathUnique

/-!
# From equivariant polynomial paths to additive parameters

Compare the paths at (x+y)t and at the product of xt with yt.
They have the same tangent in t, so uniqueness on the reduced root
line gives additivity after specializing t to one.
-/
namespace CharTwo.AffineGroup.Flag
open Polynomial Point
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P}
    {P : G.Point K[X]}

namespace Path

def scale (P : G.Point K[X]) (c : K) : G.Point K[X] := Point.extend (aeval (C c * X)) P

theorem scale_eval (P : G.Point K[X]) (c : K) (x : A) :
    (scale P c).eval x = (P.eval x).comp (C c * X) := by
  rw [scale,Point.extend_eval,aeval_def,Polynomial.algebraMap_eq]
  rfl

theorem scale_at (P : G.Point K[X]) (c t : K) :
    specializeAt t (scale P c) = specializeAt (c*t) P := by
  apply Point.ext
  apply AlgHom.ext
  intro x
  rw [specializeAt_eval,scale_eval,eval_comp,eval_mul,eval_C,eval_X,specializeAt_eval]

theorem Scaled.scale (h : Scaled F a P) (c : K) : Scaled F a (Path.scale P c) where
  center := by rw [scale_at,mul_zero,h.center]
  scaling _ _ := by rw [scale_at,scale_at,h.scaling,mul_left_comm]

variable [Infinite K]

theorem Scaled.add (h : Scaled F a P) (hs : d.RootSupport) (hr : d.NoDouble)
    (ha : a ∈ d.signedRoots) (x y : K) :
    specializeAt (x+y) P = specializeAt x P * specializeAt y P := by
  have he : Path.scale P (x+y) = Path.scale P x * Path.scale P y := by
    apply (h.scale _).unique ((h.scale _).mul (h.scale _)) hs hr ha
    intro z
    rw [(h.scale _).first_product (h.scale _),scale_eval,scale_eval,scale_eval,
      Arc.coeff_one_comp_mul,Arc.coeff_one_comp_mul,Arc.coeff_one_comp_mul,add_mul]
  apply_fun specializeAt (1 : K) at he
  simpa only [map_mul,scale_at,mul_one] using he

def Scaled.parameter (h : Scaled F a P) (hs : d.RootSupport) (hr : d.NoDouble)
    (ha : a ∈ d.signedRoots) : F.Parameter a where
  u x := specializeAt x P
  zero := h.center
  add := h.add hs hr ha
  regular b := ⟨P.eval b,fun _ => (specializeAt_eval _ _ _).symm⟩
  scales := h.scaling

theorem Scaled.parameter_path (h : Scaled F a P) (hs : d.RootSupport) (hr : d.NoDouble)
    (ha : a ∈ d.signedRoots) : (h.parameter hs hr ha).path = P :=
  polynomial_ext fun t => (h.parameter hs hr ha).path_at t

end Path

namespace Parameter
variable [Infinite K] (p q : F.Parameter a)

theorem scaled : Path.Scaled F a p.path where
  center := by rw [p.path_at,p.zero]
  scaling t x := by rw [p.path_at,p.path_at,p.scales]

theorem unique [CharP K 2] (hs : d.RootSupport) (hr : d.NoDouble) (ha : a ∈ d.signedRoots)
    (hv : p.vector = q.vector) (x : K) : p.u x = q.u x := by
  have he := p.scaled.unique q.scaled hs hr ha (fun b => by
    rw [← p.vector_apply,← q.vector_apply,hv])
  rw [← p.path_at,← q.path_at,he]

end Parameter

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem Data.RootSupport.parameter (hs : d.RootSupport) (hr : d.NoDouble) (ha : a ∈ d.signedRoots)
    {B : Subgroup (G.Point K)} (hb : F.T.τ.range ≤ B) (hc : G.Connected (B : Set (G.Point K)))
    (hB : G.Closed (B : Set (G.Point K))) {v : G.lie} (hv : v ∈ subgroupLie B)
    (hw : F.T.Weight a v) : ∃ p : F.Parameter a, p.vector = v ∧ ∀ x, p.u x ∈ B := by
  obtain ⟨f,hf⟩ := d.formalPath hb hc hv hw
  have hn := d.signedRoot_ne ⟨_,ha⟩
  have he := f.scaled d hn
  refine ⟨he.parameter hs hr ha,?_,f.mem d hn hB⟩
  apply Subtype.ext
  apply Dual.ext
  intro x
  rw [Parameter.vector_apply,he.parameter_path,f.coeff,hf]

end
end CharTwo.AffineGroup.Flag
