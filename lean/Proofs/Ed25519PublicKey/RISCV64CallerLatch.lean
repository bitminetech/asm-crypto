import Proofs.Ed25519PublicKey.RISCV64CallerMask
import Proofs.Ed25519PublicKey.RISCV64PointMulControlSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

private theorem byteAtBranch (j : Fin 4) :
    (pointMulInstructions.flatMap Array.toList)[254 + j.val]! = scalarBranchParcel[j.val]! := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
theorem scalarLatch_fromText {s : CPU} {base : Addr}
    (text : CallerText pointMulInstructions base 386 s)
    (pc : s.pc = base + 252#64)
    (even : base.toNat % 2 = 0) : ScalarLatchPlacement s := by
  let updated := scalarDecremented s
  have startEven : s.pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven base 252 even (by decide)
  have split : pointMulInstructions.take 93 ++ scalarDecrementImage ++ pointMulInstructions.drop 94 =
      pointMulInstructions := by decide +kernel
  have noData : dataEvents scalarDecrementCode s = [] := rfl
  have step : SegmentAccess scalarDecrementImage scalarDecrementCode s updated :=
    segmentFromLoadedText base (pointMulInstructions.take 93) scalarDecrementImage (pointMulInstructions.drop 94)
      scalarDecrementCode pc startEven (by rw [split]; exact text.loaded) 386 text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun a h => by rw [noData] at h; exact False.elim (List.not_mem_nil h))
      (fun a h => by rw [noData] at h; exact False.elim (List.not_mem_nil h))
  have branchPC : updated.pc = base + 254#64 := by
    change s.pc + 2#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have branchEven : updated.pc.toNat % 2 = 0 := by
    rw [branchPC]
    exact forwardEven base 254 even (by decide)
  have memory : updated.mem = s.mem := rfl
  have fetch : FetchPlacement updated.mem updated.pc := by
    refine ⟨branchEven, ?_, ?_⟩
    · rw [branchPC]
      exact text.ram.offset (k := 254) (size := 4) (by decide) (by decide)
    · rw [branchPC, memory]
      apply (allPerm_true_iff _ _ _ _).mpr
      intro i fit
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (allPerm_true_iff _ _ _ _).mp text.exec _ (by omega)
  have opcode (i : Nat) (fit : i < scalarBranchParcel.size) :
      updated.mem.read8 (updated.pc + BitVec.ofNat 64 i) = scalarBranchParcel[i]!.toBitVec := by
    have small : i < 4 := fit
    have bound : 254 + i < byteLength pointMulInstructions := by
      have len : 258 ≤ byteLength pointMulInstructions := by decide +kernel
      omega
    have value := text.loaded (254 + i) bound
    rw [branchPC, memory, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (congrArg UInt8.toBitVec value).trans (congrArg UInt8.toBitVec (byteAtBranch ⟨i, small⟩))
  exact ⟨step, branchEven, fetch, opcode⟩

end Crypto.Ed25519.PublicKey.RISCV64
