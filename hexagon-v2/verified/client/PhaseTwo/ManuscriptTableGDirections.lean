import PhaseTwo.ManuscriptTableGOrderThree

/-!
# Borel times the translated centralizer

Realize velocities by curves. If the two sets of directions span, the
ordered product is dense and the resulting Borel orbit is dense in the
conjugacy class.
-/

noncomputable section
namespace PhaseTwo.ManuscriptTable.GTwo

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 50000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span
open CharTwo.DegreeTable CharTwo.G2SL4
open _root_.PhaseTwo.ManuscriptOrbit

variable (ht : HasType d typeG2)

namespace SemisimpleClass

variable {p : d.RootGroups} {z : Kˣ} {a : F.P} {x : G.lie}

variable {t u : G.Point K} {H : Subgroup (G.Point K)}

def directions (H : Subgroup (G.Point K)) : Submodule K G.lie where
  carrier := {x | ∀ c : K, Along (H : Set (G.Point K)) (c • x)}
  zero_mem' := fun c => by rw [smul_zero]; exact Along.zero H.one_mem
  add_mem' := fun hx hy c => by
    rw [smul_add]
    exact (hx c).add (hy c) (fun _ h _ k => H.mul_mem h k)
  smul_mem' := fun c _ hx b => by rw [smul_smul]; exact hx _

def central (t : G.Point K) : Subgroup (G.Point K) :=
  Subgroup.centralizer ({t} : Set (G.Point K))

def space (F : G.Flag) (u t : G.Point K) : Submodule K G.lie :=
  directions F.plus ⊔ (directions (central t)).map (localAd u)

def products (F : G.Flag) (u t : G.Point K) : Set (G.Point K) :=
  {g | ∃ b ∈ F.plus, ∃ v ∈ central t, b * (u*v*u⁻¹) = g}

section

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem borel (hx : x ∈ directions F.plus) : x ∈ space F u t :=
  Submodule.mem_sup_left hx

theorem shifted (hx : x ∈ directions (central t)) : localAd u x ∈ space F u t :=
  Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)

theorem all (h : ∀ x, x ∈ space F u t) : G.AllDirections (products F u t) := by
  intro v
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (h v)
  obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hy
  have hx' : Along (F.plus : Set (G.Point K)) x := by
    simpa only [one_smul] using hx (1 : K)
  have hz' : Along (central t : Set (G.Point K)) z := by
    simpa only [one_smul] using hz (1 : K)
  obtain ⟨a,ha,ma⟩ := hx'
  obtain ⟨b,hb,mb⟩ := hz'
  exact ⟨_,ha.mul (hb.conj u),fun c => ⟨_,ma c,_,mb c,rfl⟩⟩

theorem simplify {b v : G.Point K} (h : v ∈ central t) :
    b * (u*v*u⁻¹) * (u*t*u⁻¹) * (b * (u*v*u⁻¹))⁻¹ =
      b * (u*t*u⁻¹) * b⁻¹ := by
  have he : v * t = t * v := Subgroup.mem_centralizer_singleton_iff.mp h
  have h' : v*t*v⁻¹ = t := by rw [he,mul_inv_cancel_right]
  calc
    _ = b * (u * (v*t*v⁻¹) * u⁻¹) * b⁻¹ := by group
    _ = _ := by rw [h']

end

theorem dense (red : G.Reductive) (h : ∀ x, x ∈ space F u t)
    (f : A) (hf : ∀ b ∈ F.plus, (b * (u*t*u⁻¹) * b⁻¹).eval f = 0) :
    ∀ g : G.Point K, (g * (u*t*u⁻¹) * g⁻¹).eval f = 0 := by
  let := red.domain
  obtain ⟨a,ha⟩ := conjugation_eval (u*t*u⁻¹) f
  have hz : a = 0 := by
    apply (all h).dense
    rintro _ ⟨b,hb,v,hv,rfl⟩
    rw [ha,simplify hv,hf b hb]
  intro g
  rw [← ha,hz,map_zero]

omit [Algebra.FiniteType K A] in
theorem parameter (q : F.Parameter a) (hm : ∀ c, q.u c ∈ H) : q.vector ∈ directions H :=
  fun c => ⟨_,HasVelocity.parameter q c,fun _ => hm _⟩

omit [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2] in
theorem diagonal (hx : x ∈ subgroupLie F.T.τ.range)
    (h : F.T.τ.range ≤ H) : x ∈ directions H :=
  fun c => ⟨_,F.T.line_velocity ((subgroupLie F.T.τ.range).smul_mem c hx),fun _ => h ⟨_,rfl⟩⟩

omit [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2] in
theorem diagonal_central (t : TorusPoints K F.rank) : F.T.τ.range ≤ central (F.T.τ t) := by
  rintro _ ⟨v,rfl⟩
  exact Subgroup.mem_centralizer_singleton_iff.mpr
    (by unfold Commute SemiconjBy; rw [← map_mul,mul_comm,map_mul])

omit [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2] in
theorem centralizes {t : TorusPoints K F.rank} (q : F.Parameter a) (hc : character a t = 1)
    (c : K) : q.u c ∈ central (F.T.τ t) := by
  have he := q.scales t c
  rw [hc,Units.val_one,one_mul,mul_inv_eq_iff_eq_mul] at he
  exact Subgroup.mem_centralizer_singleton_iff.mpr he.symm

end SemisimpleClass
end PhaseTwo.ManuscriptTable.GTwo
