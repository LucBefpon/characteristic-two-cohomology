import PhaseTwo.ACHexTable
import PhaseTwo.ACNoJet

/-! # The quadratic form on the six extremal coordinates is a square -/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge


variable {s m : Node d} {p : d.RootGroups} {f : Vec A}

def six (f : Vec A) : A := f 0 * f 7 + f 1 * f 6 + f 2 * f 5

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem left_mul (g : G.Point K) (u v : A) :
    G.regularL g (u*v) = G.regularL g u * G.regularL g v :=
  map_mul (Arc.leftPull g) u v

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem left_sq (g : G.Point K) (u : A) : G.regularL g (u^2) = (G.regularL g u)^2 :=
  map_pow (Arc.leftPull g) u 2

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem HexFamily.torus (h : HexFamily p s m f) (t : TorusPoints K F.rank) :
    G.regularL (F.T.τ t) (six f) = six f := by
  have he (i j : Fin 8) (hij : hexWeight s m i + hexWeight s m j = 0) :
      G.regularL (F.T.τ t) (f i*f j) = f i*f j := by
    rw [left_mul,(h.weight i).scale,(h.weight j).scale,smul_mul_assoc,mul_smul_comm,
      smul_smul,← Units.val_mul,← character_add,hij,character_zero,Units.val_one,one_smul]
  rw [six,map_add,map_add,he 0 7 (neg_add_cancel _),he 1 6 (neg_add_cancel _),
    he 2 5 (neg_add_cancel _)]

section
omit [Algebra.FiniteType K A] [IsAlgClosed K]

theorem HexTable.short (h : HexTable p s m f) (t : K) :
    G.regularL ((rootAt p s).plus.u t) (six f) = six f + (t • f 5)^2 ∧
    G.regularL ((rootAt p s).minus.u t) (six f) = six f + (t • f 2)^2 := by
  have h2 : (2 : A) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (algebraMap K A) (show (2 : K) = 0 from CharP.cast_eq_zero K 2)
  constructor
  · simp only [six,map_add,left_mul,h.s7.up,h.s7.raise,h.s1.up,h.s1.raise,h.s5.up,
      h.s5.raise,pow_one,Algebra.smul_def,map_pow]
    ring_nf
    simp [h2]
  simp only [six,map_add,left_mul,h.s7.down,h.s7.lower,h.s1.down,h.s1.lower,h.s5.down,
    h.s5.lower,pow_one,Algebra.smul_def,map_pow]
  ring_nf
  simp [h2]

theorem HexTable.long (h : HexTable p s m f) (t : K) :
    G.regularL ((rootAt p m).plus.u t) (six f) = six f ∧
    G.regularL ((rootAt p m).minus.u t) (six f) = six f := by
  have h2 : (2 : A) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (algebraMap K A) (show (2 : K) = 0 from CharP.cast_eq_zero K 2)
  constructor
  · simp only [six,map_add,left_mul,h.m7.up,h.m0.up,h.m6.up,h.m6.raise,h.m2.up,h.m2.raise,
      pow_one,Algebra.smul_def]
    ring_nf
    simp [h2]
  simp only [six,map_add,left_mul,h.m7.down,h.m0.down,h.m6.down,h.m6.lower,h.m2.down,
    h.m2.lower,pow_one,Algebra.smul_def]
  ring_nf
  simp [h2]

theorem square_step {g x : G.Point K} {u z w : A}
    (hg : G.regularL g⁻¹ u = u + z^2) (hx : G.regularL x⁻¹ u = u + w^2) :
    ∃ a, G.regularL (x*g)⁻¹ u = u + a^2 := by
  refine ⟨z + G.regularL g⁻¹ w,?_⟩
  rw [mul_inv_rev,map_mul,mul_apply_eq_comp,hx,map_add,hg,left_sq,AffineGroup.add_sq K,add_assoc]

end

theorem HexFamily.square (h : HexFamily p s m f) (red : G.Reductive) (fr : Hexagon d s m) :
    ∃ w : A, w^2 = six f := by
  have he {n : Fin 8} (hn : n ≠ 7) : G.ε (f n) = 0 := by
    have hz := (h.weight n).at_one (hex_lesser red n hn)
    rwa [Point.one_eval,Algebra.algebraMap_self_apply] at hz
  have hs := (d.index_geometry red).1
  apply translated_square red
  · intro v
    have h0 : SectionWeight d (shortTop s m) (-shortTop s m) (f 0) := h.weight 0
    rw [six,map_add,map_add,v.property _ _,v.property _ _,v.property _ _,
      h0.no_jet red (fr.root hs.signed) v]
    simp [he (n := 0) (by decide),he (n := 1) (by decide),he (n := 2) (by decide),
      he (n := 5) (by decide),he (n := 6) (by decide)]
  intro g
  apply by_simple red p (fun x => ∃ z, G.regularL x⁻¹ (six f) = six f + z^2)
  · exact ⟨0,by rw [inv_one,map_one,one_apply_eq_self,pow_two,zero_mul,add_zero]⟩
  · intro t x hx
    obtain ⟨z,hz⟩ := hx
    exact square_step hz (w := 0) (by rw [← map_inv,h.torus,pow_two,zero_mul,add_zero])
  intro i t x hx
  obtain ⟨z,hz⟩ := hx
  rcases fr.1 i with e | e <;> subst i
  · exact ⟨square_step hz (w := t • f 5) (by rw [Parameter.involution,(h.table.short t).1]),
      square_step hz (w := t • f 2) (by rw [Parameter.involution,(h.table.short t).2])⟩
  exact ⟨square_step hz (w := 0)
    (by rw [Parameter.involution,(h.table.long t).1,pow_two,zero_mul,add_zero]),
    square_step hz (w := 0)
      (by rw [Parameter.involution,(h.table.long t).2,pow_two,zero_mul,add_zero])⟩

end
end CharTwo.PhaseTwo.AC
