import Proofs.KzgVerifyCellKzgProofBatch.PacketMaterial
import Proofs.KzgVerifyCellKzgProofBatch.LinearColumns

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Assembly

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot Ready Usable)
open Crypto.Kzg.G1Fft (HasPoint same_point)
open Crypto.Kzg.TrustedSetupOfBytes (Points Settings success_decoded)
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Cryptography.Bls (G1)
open Crypto.BlsFp12Conjugate (copyWords copied_outside)
open Crypto.BlsPairingCheck (read_stored outside_store)
open Crypto.Kzg.VerifyImpl (Holds)
open Crypto.BlsG1Double (readPoint pointValue point_value)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Differences (held read_setup neg_coordinates)
variable {l : Layout} {v : Input} {a : Values} {m t : Arm64.Memory} {i : Nat}
  {r : Region} {n cap x len : Nat}

open Crypto.Kzg.VerifyBlobKzgProofBatch.Differences (Leading)
variable {cfg : Address}

def pairs (r : Region) := (slot r 268992 872).base

theorem addr (r : Region) (x len : Nat) :
    pairs r + BitVec.ofNat 64 x = (slot r (268992+x) len).base := by
  change r.base + BitVec.ofNat 64 (8+268992) + BitVec.ofNat 64 x =
    r.base + BitVec.ofNat 64 (8+(268992+x))
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc]

def Terms (v : Input) (r : Region) (m : Arm64.Memory) (a : Values) :=
  ∀ k : Linear, HasPoint m (slot r k.result 144) (a.term v k)

structure Counted (v : Input) (r : Region) (m : Arm64.Memory) (a : Values) : Prop where
  terms : Terms v r m a
  count : m.read64 (pairs r) = 2#64

structure Copied (v : Input) (r : Region) (m : Arm64.Memory) (a : Values) : Prop extends Counted v r m a where
  first : Holds m (slot r 269000 144).base (a.term v .proofs)

structure Powered (v : Input) (r : Region) (m : Arm64.Memory) (a : Values) : Prop extends Copied v r m a where
  power : BlsG2Mul.Holds m (slot r 269144 288).base v.setup.g2Monomial[64]

theorem Terms.leading (h : Terms v r m a) (ready : BatchImages.Workspace.Ready r cap n)
    (frame : Leading r x m t) (le : 268992 ≤ x) (fits : 8+x ≤ r.bytes) : Terms v r t a := by
  intro k
  exact frame.point ready (y := k.result) (by cases k <;> decide)
    (by cases k <;> simp only [Linear.result] <;> omega) fits (h k)

theorem Counted.leading (h : Counted v r m a) (ready : BatchImages.Workspace.Ready r cap n)
    (frame : Leading r x m t) (le : 269000 ≤ x) (fits : 8+x ≤ r.bytes) : Counted v r t a := by
  have valid := (ready.usable 268992 8 (by decide) (by omega)).valid
  have same := Crypto.Kzg.BatchInverse.load_same _ valid 0 (by change 0+8 ≤ 8;decide)
    (frame 268992 8 (by decide) le)
  rw [BitVec.add_zero] at same
  exact ⟨h.terms.leading ready frame (by omega) fits,same.trans h.count⟩

theorem Copied.leading (h : Copied v r m a) (ready : BatchImages.Workspace.Ready r cap n)
    (frame : Leading r x m t) (le : 269144 ≤ x) (fits : 8+x ≤ r.bytes) : Copied v r t a :=
  ⟨h.toCounted.leading ready frame (by omega) fits,
    frame.holds ready (y := 269000) (by decide) le fits h.first⟩

theorem Powered.leading (h : Powered v r m a) (ready : BatchImages.Workspace.Ready r cap n)
    (frame : Leading r x m t) (le : 269432 ≤ x) (fits : 8+x ≤ r.bytes) : Powered v r t a :=
  ⟨h.toCopied.leading ready frame (by omega) fits,
    h.power.preserve (ready.usable 269144 288 (by decide) (by omega)).valid
      (frame 269144 288 (by decide) le)⟩

theorem Terms.store (h : Terms v r m a) (ready : BatchImages.Workspace.Ready r cap n) :
    Counted v r (m.write64 (pairs r) 2#64) a := by
  have room := ready.space
  have ok := ready.usable 268992 8 (by decide) (by omega)
  exact ⟨h.leading ready (Leading.write (x := 268992) (len := 8) ready (by omega)
    (fun q _ => outside_store (a := pairs r) m 2#64 ok.valid q)) le_rfl (by omega),
    read_stored m (pairs r) 2#64⟩

theorem Counted.copy (h : Counted v r m a) (ready : BatchImages.Workspace.Ready r cap n)
    (eq : t = copyWords m (pairs r + 8#64) (slot r 268416 144).base 18) : Copied v r t a := by
  rw [addr r 8 144] at eq
  subst t
  have room := ready.space
  have ok := ready.usable 269000 144 (by decide) (by omega)
  have keep := Leading.write (x := 269000) (len := 144) (m := m) ready (by omega)
    (fun q _ => copied_outside m (slot r 269000 144).base (slot r 268416 144).base 18 ok.valid q)
  exact ⟨h.leading ready keep le_rfl (by omega),
    (BlsG1AddAffine.copied_point m _ _).trans (held (h.terms .proofs))⟩

theorem Copied.copy (h : Copied v r m a) (ready : BatchImages.Workspace.Ready r cap n) (stored : Settings cfg m v.setup)
    (eq : t = copyWords m (pairs r + 152#64) (cfg + 1198080#64) 36) : Powered v r t a := by
  rw [addr r 152 288] at eq
  subst t
  have room := ready.space
  have ok := ready.usable 269144 288 (by decide) (by omega)
  have keep := Leading.write (x := 269144) (len := 288) (m := m) ready (by omega)
    (fun q _ => copied_outside m (slot r 269144 288).base (cfg + 1198080#64) 36 ok.valid q)
  refine ⟨h.leading ready keep le_rfl (by omega),?_⟩
  unfold BlsG2Mul.Holds
  rw [BlsG2Double.point_value,BlsG2Uncompress.copy_point_value,← BlsG2Double.point_value]
  exact loaded stored (i := 64) (by decide)

#print axioms addr
#print axioms Terms.leading
#print axioms Counted.leading
#print axioms Copied.leading
#print axioms Powered.leading
#print axioms Terms.store
#print axioms Counted.copy
#print axioms Copied.copy
end Crypto.Kzg.VerifyCellKzgProofBatch.Assembly
