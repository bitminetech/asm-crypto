import Proofs.KzgVerifyCellKzgProofBatch.PacketStable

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

open Crypto.BlsMillerLoop (Stack)
variable {k : Stack}

theorem preserve (room : Table.Room l v k) (frame : Layout.StackOnly k m t)
    (h : Packet (pairs (l.scratch v)) m v a) : Packet (pairs (l.scratch v)) t v a := by
  have same := steady room frame
  have ready := room.space.valid.workspace room.ready.space
  have space := ready.space
  have valid := (ready.usable 268992 8 (by decide) (by omega)).valid
  have count := Crypto.Kzg.BatchInverse.load_same _ valid 0 (by change 0+8 ≤ 8;decide)
    (same 268992 8 (by decide) (by decide))
  rw [BitVec.add_zero] at count
  obtain ⟨before,first,power,second,neg⟩ := h
  refine ⟨count.trans before,?_,?_,?_,?_⟩
  · rw [addr _ 8 144] at first ⊢
    exact same.holds ready (y := 269000) (by decide) (by decide) (by omega) first
  · rw [addr _ 152 288] at power ⊢
    exact power.preserve (ready.usable 269144 288 (by decide) (by omega)).valid
      (same 269144 288 (by decide) (by decide))
  · rw [addr _ 440 144] at second ⊢
    exact same.holds ready (y := 269432) (by decide) (by decide) (by omega) second
  · rw [addr _ 584 288] at neg ⊢
    exact neg.preserve (ready.usable 269576 288 (by decide) (by omega)).valid
      (same 269576 288 (by decide) le_rfl)

#print axioms preserve
end Crypto.Kzg.VerifyCellKzgProofBatch.Assembly
