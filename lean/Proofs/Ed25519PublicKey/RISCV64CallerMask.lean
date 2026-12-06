import Proofs.Ed25519PublicKey.RISCV64PruneAdmission
import Proofs.Ed25519PublicKey.RISCV64PointMaskSail
import Proofs.Ed25519PublicKey.RISCV64PointLoopControl

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

structure MaskReadGrant (s : CPU) : Prop where
  ram : RAMWindow ((s.reg 18#5 >>> 3) + s.reg 9#5) 1
  read : s.mem.canRead ((s.reg 18#5 >>> 3) + s.reg 9#5) 1 = true

private theorem maskLoad_data (s : CPU) :
    dataEvents maskLoadCode s = [.read ((s.reg 18#5 >>> 3) + s.reg 9#5) .byte] := by
  simp (config := {decide := true}) [maskLoadCode, dataEvents,
    Crypto.Poly1305.RISCV64.scalar, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance]

private theorem byteAtShift (j : Fin 4) :
    (pointMulInstructions.flatMap Array.toList)[204 + j.val]! = maskShiftImage[j.val]! := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem pointMask_fromText {base : Addr} {s : CPU}
    (text : CallerText pointMulInstructions base 386 s)
    (pc : s.pc = base + 190#64) (even : base.toNat % 2 = 0)
    (grant : MaskReadGrant s) : PointMaskPlacement s := by
  let loaded := maskLoaded s
  let shifted := maskShifted s
  have startEven : s.pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven base 190 even (by decide)
  have loadGrant (a : Access) (h : a ∈ dataEvents maskLoadCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [maskLoad_data, List.mem_singleton] at h
    subst a
    exact ⟨by simpa [Access.permitted, Width.bytes, Nat.mod_one] using grant.read, grant.ram⟩
  have firstSplit : pointMulInstructions.take 76 ++ maskLoadImage ++ pointMulInstructions.drop 80 =
      pointMulInstructions := by decide +kernel
  have first : SegmentAccess maskLoadImage maskLoadCode s loaded :=
    segmentFromLoadedText base (pointMulInstructions.take 76) maskLoadImage (pointMulInstructions.drop 80)
      maskLoadCode pc startEven (by rw [firstSplit]; exact text.loaded) 386 text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun a h => (loadGrant a h).1) (fun a h => (loadGrant a h).2)
  have loadedPC : loaded.pc = base + 204#64 := by
    change s.pc + 4#64 + 2#64 + 4#64 + 4#64 = _
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl
  have loadedEven : loaded.pc.toNat % 2 = 0 := by
    rw [loadedPC]
    exact forwardEven base 204 even (by decide)
  have loadedMem : loaded.mem = s.mem := rfl
  have fetch : FetchPlacement loaded.mem loaded.pc := by
    refine ⟨loadedEven, ?_, ?_⟩
    · rw [loadedPC]
      exact text.ram.offset (k := 204) (size := 4) (by decide) (by decide)
    · rw [loadedPC, loadedMem]
      apply (allPerm_true_iff _ _ _ _).mpr
      intro i fit
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (allPerm_true_iff _ _ _ _).mp text.exec _ (by omega)
  have opcode (i : Nat) (fit : i < maskShiftImage.size) :
      loaded.mem.read8 (loaded.pc + BitVec.ofNat 64 i) = maskShiftImage[i]!.toBitVec := by
    have small : i < 4 := fit
    have bound : 204 + i < byteLength pointMulInstructions := by
      have len : 208 ≤ byteLength pointMulInstructions := by decide +kernel
      omega
    have value := text.loaded (204 + i) bound
    rw [loadedPC, loadedMem, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (congrArg UInt8.toBitVec value).trans (congrArg UInt8.toBitVec (byteAtShift ⟨i, small⟩))
  have shiftedPC : shifted.pc = base + 208#64 := by
    change loaded.pc + 4#64 = _
    rw [loadedPC, BitVec.add_assoc]
    rfl
  have shiftedEven : shifted.pc.toNat % 2 = 0 := by
    rw [shiftedPC]
    exact forwardEven base 208 even (by decide)
  have shiftedMem : shifted.mem = s.mem := loadedMem
  have lastSplit : pointMulInstructions.take 81 ++ maskTailImage ++ pointMulInstructions.drop 85 =
      pointMulInstructions := by decide +kernel
  have noData : dataEvents maskTailCode shifted = [] := rfl
  have tail : SegmentAccess maskTailImage maskTailCode shifted (execute maskTailCode shifted) :=
    segmentFromLoadedText base (pointMulInstructions.take 81) maskTailImage (pointMulInstructions.drop 85)
      maskTailCode shiftedPC shiftedEven (by
        rw [lastSplit]
        intro j fit
        change UInt8.ofBitVec (shifted.mem.read8 (base + BitVec.ofNat 64 j)) = _
        rw [shiftedMem]
        exact text.loaded j fit) 386 text.ram
      (by rw [shiftedMem]; exact text.exec)
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun a h => by rw [noData] at h; exact False.elim (List.not_mem_nil h))
      (fun a h => by rw [noData] at h; exact False.elim (List.not_mem_nil h))
  exact ⟨first, fetch, opcode, tail⟩

end Crypto.Ed25519.PublicKey.RISCV64
