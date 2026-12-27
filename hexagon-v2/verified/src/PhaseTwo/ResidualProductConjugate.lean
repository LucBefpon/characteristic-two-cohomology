import PhaseTwo.ResidualProductTorus
import PhaseTwo.ChartAmbient

/-!
# Conjugation on the chart after squaring the remaining torus coordinates
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

variable {B R R' : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing R'] [Algebra K R'] {N : AffineGroup K B} {U : N.Torus F.rank}
    {S : N.Torus s} {θ : N.Hom N} {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

variable {H : Subgroup (N.Point K)}

open _root_.PhaseTwo.Chart CharTwo.ExtensionA204.IntegrationDischarge
open MvPolynomial
variable {C D ι : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {p q : ℕ}

variable [Infinite K]

theorem Factors.inverse_test (f : Factors H S θ) (t : Fin s → Rˣ) :
    θ.point (S.splitMap.hom R t) = (S.splitMap.hom R t)⁻¹ := by
  have he (x : Fin s → Kˣ) :
      (postchart S θ).hom K x = (cochart S (-LinearMap.id)).hom K x := by
    change θ.point (S.splitMap.hom K x) =
      S.splitMap.hom K (pushUnits K (-LinearMap.id) x)
    rw [pushUnits_neg,pushUnits_id,map_inv,S.splitMap_ground]
    exact f.inverse _ ⟨x,rfl⟩
  have h := SplitMap.hom_ext he R t
  change θ.point (S.splitMap.hom R t) =
      S.splitMap.hom R (pushUnits R (-LinearMap.id) t) at h
  rw [pushUnits_neg,pushUnits_id,map_inv] at h
  exact h

theorem TorusPosition.last_torus (z : TorusPosition F w π U S θ)
    (c : CocharacterForm F w π ρ) (b : Fin (s-a_w w) → Rˣ) :
    torusPoint U c.B b = S.splitMap.hom R ((c.splitUnits R).symm (1,b)) := by
  have he := z.factor_torus c 1 b
  have h : torusPoint U c.A (1 : Fin (a_w w) → Rˣ) = 1 := by
    rw [torusPoint,map_one,map_one]
  rw [h,map_one,inv_one,mul_one,one_mul] at he
  exact he

namespace CocharacterForm

variable (c : CocharacterForm F w π ρ)

def translator (U : N.Torus F.rank) (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ) :=
  torusPoint U c.A a * torusPoint U c.B b

theorem factor_square (sep : N.separating) (z : TorusPosition F w π U S θ)
    (f : Factors (fixed θ) S θ) (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ)
    (m : (Hull.scheme (fixed θ)).Point R) :
    c.factor U θ a (b^2) m =
      c.translator U a b * (Hull.incl (fixed θ)).point m * (θ.point (c.translator U a b))⁻¹ := by
  let v := torusPoint U c.B b
  have hb : torusPoint U c.B (b^2) = v^2 := by
    dsimp only [v]
    rw [torusPoint,torusPoint,map_pow,map_pow]
  have hc : v ∈ Subgroup.center (N.Point R) := by
    dsimp only [v]
    rw [z.last_torus c b]
    exact torus_central sep f.central _
  have hi : θ.point v = v⁻¹ := by
    dsimp only [v]
    rw [z.last_torus c b,f.inverse_test]
  let u := torusPoint U c.A a
  let x := (Hull.incl (fixed θ)).point m
  rw [factor,hb]
  change u * x * (θ.point u)⁻¹ * v^2 = (u*v)*x*(θ.point (u*v))⁻¹
  rw [map_mul,hi,mul_inv_rev,inv_inv,mul_assoc (u*x),
    Subgroup.mem_center_iff.mp ((Subgroup.center _).pow_mem hc 2) (θ.point u)⁻¹,
    mul_assoc u v x,← Subgroup.mem_center_iff.mp hc x,sq]
  group

end CocharacterForm

variable {j : N.Hom G}

omit [Infinite K] in
theorem commute_fixed (hθ : j.comp θ = (conjugate n).comp j) (f : Factors (fixed θ) S θ)
    (m : (Hull.scheme (fixed θ)).Point R) :
    base R n * (j.comp (Hull.incl (fixed θ))).point m =
      (j.comp (Hull.incl (fixed θ))).point m * base R n := by
  let x := (Hull.incl (fixed θ)).point m
  have he : j.point (θ.point x) = (conjugate n).point (j.point x) :=
    congrArg (fun u : N.Hom G => u.point x) hθ
  have h : θ.point x = x := f.fixed_test m
  rw [h,conjugate_point] at he
  change base R n * j.point x = j.point x * base R n
  calc
    _ = base R n * ((base R n)⁻¹ * j.point x * base R n) := congrArg (base R n * ·) he
    _ = _ := by group

omit [Infinite K] in
theorem move_theta (hθ : j.comp θ = (conjugate n).comp j) (hi : n^2 = 1) (x : N.Point R) :
    (j.point (θ.point x))⁻¹ * base R n = base R n * (j.point x)⁻¹ := by
  have he : j.point (θ.point x) = (conjugate n).point (j.point x) :=
    congrArg (fun u : N.Hom G => u.point x) hθ
  have hn : base R n * base R n = 1 := by rw [← base_mul,← sq,hi,base_one]
  calc
    _ = (base R n)⁻¹ * ((j.point x)⁻¹ * (base R n * base R n)) := by
      rw [he,conjugate_point]
      group
    _ = _ := by rw [hn,mul_one,inv_eq_of_mul_eq_one_right hn]

theorem CocharacterForm.chart_square (c : CocharacterForm F w π ρ)
    (sep : N.separating) (z : TorusPosition F w π U S θ) (f : Factors (fixed θ) S θ)
    (hθ : j.comp θ = (conjugate n).comp j) (hi : n^2 = 1)
    (v : Motion G ι) (x : ι → R) (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ)
    (m : (Hull.scheme (fixed θ)).Point R) :
    chartPoint v j n (c.factor U θ a (b^2) m) x x =
      (v.atR x * j.point (c.translator U a b)) *
      ((j.comp (Hull.incl (fixed θ))).point m * base R n) *
      (v.atR x * j.point (c.translator U a b))⁻¹ := by
  rw [chartPoint,c.factor_square sep z f,map_mul,map_mul,map_inv,mul_assoc _ _ (base R n),
    mul_assoc _ _ (base R n),move_theta hθ hi]
  change _ = _ * (j.point ((Hull.incl (fixed θ)).point m) * base R n) * _
  group

end
end PhaseTwo.Residual

