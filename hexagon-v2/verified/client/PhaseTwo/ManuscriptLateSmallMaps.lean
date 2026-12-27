import PhaseTwo.ManuscriptLateSmallFamily

/-! # Corollary 12.4, regular maps to the special orthogonal groups -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}

variable (K)

def leftMatrix (R : Type) [CommRing R] [Algebra K R] : (spin₄ K).Point R →* Sp.Mat 1 R :=
  (Sp.points K 1 R).toMonoidHom.comp (fstHom (spin₃ K) (spin₃ K)).point
def rightMatrix (R : Type) [CommRing R] [Algebra K R] : (spin₄ K).Point R →* Sp.Mat 1 R :=
  (Sp.points K 1 R).toMonoidHom.comp (sndHom (spin₃ K) (spin₃ K)).point

def map₃ (R : Type) [CommRing R] [Algebra K R] [CharP R 2] :
    (spin₃ K).Point R →* SO.End 1 false R where
  toFun g := (E₃ R).action (stable₃ (Sp.points K 1 R g))
  map_one' := by
    apply Matrix.mulVec_injective
    funext x
    apply (E₃ R).inj
    rw [(E₃ R).acts,Matrix.one_mulVec,map_one,Sp.Mat.one,Matrix.transpose_one,one_mul,mul_one]
  map_mul' g h := by
    apply Matrix.mulVec_injective
    funext x
    apply (E₃ R).inj
    rw [← Matrix.mulVec_mulVec,(E₃ R).acts,(E₃ R).acts,(E₃ R).acts,map_mul]
    simp only [Sp.Mat.mul,Matrix.transpose_mul,mul_assoc]

def cover₃ : Family (spin₃ K) 1 false where
  ρ := map₃ K
  natural := by
    intro R S _ _ _ _ _ _ g φ
    exact (E₃ R).natural (g := (Sp.points K 1 R g)) (h := (Sp.points K 1 R g)) (F := E₃ S)
      φ.toRingHom (stable₃ _) (stable₃ _) rfl rfl (fun x => embed₃_map x φ.toRingHom)
  domain := by
    intro R _ _ _ _ g
    exact (E₃ R).preserves (g := (Sp.points K 1 R g)) (h := (Sp.points K 1 R g)) (stable₃ _) (by decide)
      (fun _ => rfl)

theorem acts₃ [Algebra K R] [CharP R 2] (g : (spin₃ K).Point R)
    (x : Space 1 false R) :
    three (((cover₃ K).ρ R g).mulVec x) =
      (Sp.points K 1 R g).val * three x * (Sp.points K 1 R g).val.transpose :=
  (E₃ R).acts (stable₃ (Sp.points K 1 R g)) x


def map₄ (R : Type) [CommRing R] [Algebra K R] [CharP R 2] :
    (spin₄ K).Point R →* SO.End 2 true R where
  toFun g := (E₄ R).action (stable₄ (leftMatrix K R g) (rightMatrix K R g))
  map_one' := by
    apply Matrix.mulVec_injective
    funext x
    apply (E₄ R).inj
    rw [(E₄ R).acts,Matrix.one_mulVec,map_one,map_one,Sp.Mat.one,Matrix.transpose_one,one_mul,mul_one]
  map_mul' g h := by
    apply Matrix.mulVec_injective
    funext x
    apply (E₄ R).inj
    rw [← Matrix.mulVec_mulVec,(E₄ R).acts,(E₄ R).acts,(E₄ R).acts,map_mul,map_mul]
    simp only [Sp.Mat.mul,Matrix.transpose_mul,mul_assoc]

def cover₄ : Family (spin₄ K) 2 true where
  ρ := map₄ K
  natural := by
    intro R S _ _ _ _ _ _ g φ
    exact (E₄ R).natural (g := (leftMatrix K R g)) (h := (rightMatrix K R g)) (F := E₄ S)
      φ.toRingHom (stable₄ _ _) (stable₄ _ _) rfl rfl (fun x => embed₄_map x φ.toRingHom)
  domain := by
    intro R _ _ _ _ g
    exact (E₄ R).preserves (g := (leftMatrix K R g)) (h := (rightMatrix K R g)) (stable₄ _ _) (by decide)
      (fun ht => by contradiction)

theorem acts₄ [Algebra K R] [CharP R 2] (g : (spin₄ K).Point R)
    (x : Space 2 true R) :
    four (((cover₄ K).ρ R g).mulVec x) =
      (leftMatrix K R g).val * four x * (rightMatrix K R g).val.transpose :=
  (E₄ R).acts (stable₄ (leftMatrix K R g) (rightMatrix K R g)) x


def map₅ (R : Type) [CommRing R] [Algebra K R] [CharP R 2] :
    (spin₅ K).Point R →* SO.End 2 false R where
  toFun g := (E₅ R).action (stable₅ (Sp.points K 2 R g))
  map_one' := by
    apply Matrix.mulVec_injective
    funext x
    apply (E₅ R).inj
    rw [(E₅ R).acts,Matrix.one_mulVec,map_one,Sp.Mat.one,Matrix.transpose_one,one_mul,mul_one]
  map_mul' g h := by
    apply Matrix.mulVec_injective
    funext x
    apply (E₅ R).inj
    rw [← Matrix.mulVec_mulVec,(E₅ R).acts,(E₅ R).acts,(E₅ R).acts,map_mul]
    simp only [Sp.Mat.mul,Matrix.transpose_mul,mul_assoc]

def cover₅ : Family (spin₅ K) 2 false where
  ρ := map₅ K
  natural := by
    intro R S _ _ _ _ _ _ g φ
    exact (E₅ R).natural (g := (Sp.points K 2 R g)) (h := (Sp.points K 2 R g)) (F := E₅ S)
      φ.toRingHom (stable₅ _) (stable₅ _) rfl rfl (fun x => embed₅_map x φ.toRingHom)
  domain := by
    intro R _ _ _ _ g
    exact (E₅ R).preserves (g := (Sp.points K 2 R g)) (h := (Sp.points K 2 R g)) (stable₅ _) (by decide)
      (fun _ => rfl)

theorem acts₅ [Algebra K R] [CharP R 2] (g : (spin₅ K).Point R)
    (x : Space 2 false R) :
    five (((cover₅ K).ρ R g).mulVec x) =
      (Sp.points K 2 R g).val * five x * (Sp.points K 2 R g).val.transpose :=
  (E₅ R).acts (stable₅ (Sp.points K 2 R g)) x

end
end PhaseTwo.ManuscriptLate.Small
