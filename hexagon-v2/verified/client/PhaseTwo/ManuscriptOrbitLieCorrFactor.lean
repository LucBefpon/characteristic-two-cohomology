import PhaseTwo.ManuscriptOrbitLieCorrStep

/-!
# Removing all noncentral torus weights over arbitrary test algebras

An element reducing to the stabilizer which commutes with the fixed
torus modulo the stabilizer is a product from the moving Levi and
the reduced stabilizer. This is the reduction to the moving Levi needed
for the Lie fiber in the central translations corollary.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.LieTranslation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.Lattice CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Extension.WeylInvolutions CharTwo.Symbol CharTwo.Highest

variable {U : Y.SubgroupEquations} {J H : Subgroup (Y.Point K)} {f : Y.Point K}
    {r : ℕ} {T : Y.Torus r} {t : TorusPoints K r}
    {I : Ideal R} {g : Y.Point R} {v : Y.lie}

theorem commutes (hf : f ∈ T.τ.range) {x : Y.Point R}
    (hx : x ∈ (closed (T.central ⊤)).points R) : (conjugate f⁻¹).point x = x := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [Hom.point_eval,← sub_eq_zero,← map_sub]
  apply ((closed (T.central ⊤)).test _ _).mp hx
  intro g hg
  have h := Subgroup.mem_centralizer_iff.mp (T.central_commutes _ hg) f hf
  rw [map_sub,← Hom.point_eval,conjugate_at,inv_inv,h,mul_inv_cancel_right,sub_self]

theorem adjusted.remove (hg : adjusted T U g) (ht : T.τ.range ≤ J)
    (hi : U.ideal ≤ Hull.ideal J) {y z : Y.Point R}
    (hy : y ∈ (closed (T.central ⊤)).points R) (hz : z ∈ (closed J).points R) :
    adjusted T U (y⁻¹*g*z⁻¹) := by
  intro f hf
  have he : relative f (y⁻¹*g*z⁻¹) =
      z * relative f g * ((conjugate f⁻¹).point z)⁻¹ := by
    rw [relative,relative,map_mul,map_mul,map_inv,map_inv,commutes hf hy]
    group
  have hz' := points_le (V := closed J) hi hz
  have hf' : base R f ∈ U.points R :=
    U.extend (Algebra.ofId K R) f ((U.test K f).mpr fun _ ha => hi ha f (ht hf))
  rw [he,conjugate_point,base_inv,inv_inv]
  exact (U.points R).mul_mem ((U.points R).mul_mem hz' (hg f hf))
    ((U.points R).inv_mem ((U.points R).mul_mem ((U.points R).mul_mem hf' hz')
      ((U.points R).inv_mem hf')))

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem near (redY : Y.Reductive) (ht : T.τ.range ≤ J)
    (hu : tangent U ≤ joint (T.central ⊤) J) (hj : Y.Connected (J : Set (Y.Point K)))
    (hi : U.ideal ≤ Hull.ideal J) (m : ℕ) (hm : I^(2^m : ℕ) = ⊥)
    (hx : reduce I g = 1) (hg : adjusted T U g) :
    ∃ y ∈ (closed (T.central ⊤)).points R, ∃ z ∈ (closed J).points R, y*z = g := by
  induction m generalizing I g with
  | zero =>
    rw [pow_zero,pow_one] at hm
    subst I
    exact ⟨1,((closed (T.central ⊤)).points R).one_mem,1,((closed J).points R).one_mem,by
      rw [one_mul,reduce_bot (hx.trans (map_one _).symm)]⟩
  | succ m ih =>
    obtain ⟨y,hy,z,hz,he⟩ := correction redY ht hu hj ⟨_,hm⟩ hx hg
    have h : reduce (I^2) (y⁻¹*g*z⁻¹) = 1 := by
      rw [map_mul,map_mul,map_inv,map_inv,he,map_mul,inv_mul_cancel_left,mul_inv_cancel]
    rw [pow_succ',pow_mul] at hm
    obtain ⟨y',hy',z',hz',he'⟩ := ih hm h (hg.remove ht hi hy hz)
    refine ⟨y*y',((closed (T.central ⊤)).points R).mul_mem hy hy',
      z'*z,((closed J).points R).mul_mem hz' hz,?_⟩
    rw [mul_assoc,← mul_assoc y',he']
    group

theorem factor (redY : Y.Reductive) (ht : T.τ.range ≤ J)
    (hu : tangent U ≤ joint (T.central ⊤) J) (hj : Y.Connected (J : Set (Y.Point K)))
    (hi : U.ideal ≤ Hull.ideal J) {E : Y.SubgroupEquations}
    (hr : Hull.ideal J ≤ E.ideal.radical) (he : g ∈ E.points R) (hg : adjusted T U g) :
    ∃ y ∈ (closed (T.central ⊤)).points R, ∃ z ∈ (closed J).points R, y*z = g := by
  let I := (Hull.ideal J).map g.eval.toRingHom
  let := Algebra.FiniteType.isNoetherianRing K A
  have hf : I.FG := Ideal.FG.map (Ideal.fg_of_isNoetherianRing _) _
  have hn : I ≤ (⊥ : Ideal R).radical := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    obtain ⟨n,hn⟩ := hr ha
    exact ⟨n,Ideal.mem_bot.mpr (by rw [← map_pow]; exact (E.test _ _).mp he hn)⟩
  obtain ⟨m,hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hn hf
  have hm' : I^(2^m : ℕ) = ⊥ := bot_unique ((Ideal.pow_le_pow_right
    (Nat.lt_two_pow_self (n := m)).le).trans hm)
  have hx : reduce I g ∈ (closed J).points _ := by
    apply ((closed J).test _ _).mpr
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem g.eval.toRingHom ha)
  obtain ⟨x,hx',he'⟩ := lift_closed hj ⟨_,hm'⟩ hx
  have h₁ : reduce I (g*x⁻¹) = 1 := by rw [map_mul,map_inv,he',mul_inv_cancel]
  have h₂ := hg.remove ht hi ((closed (T.central ⊤)).points R).one_mem hx'
  rw [inv_one,one_mul] at h₂
  obtain ⟨y,hy,z,hz,heq⟩ := near redY ht hu hj hi m hm' h₁ h₂
  exact ⟨y,hy,z*x,((closed J).points R).mul_mem hz hx',by
    rw [← mul_assoc,heq,inv_mul_cancel_right]⟩

end PhaseTwo.ManuscriptOrbit.LieTranslation
