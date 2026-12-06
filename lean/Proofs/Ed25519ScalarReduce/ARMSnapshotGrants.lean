import Proofs.Ed25519ScalarReduce.ARMPrepared

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.ARM64.Imported
open Crypto.Ed25519.PublicKey.ARM64 (CoordinateSnapshotGrant snapshotSrc snapshotDst
  snapshotOffset_normalized copyAsWords)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite)

theorem Invocation.first_snapshot_grants {base : Addr} (call : Invocation base) (off : Nat)
    (fits : off + 32 ≤ 64) : CoordinateSnapshotGrant (beforeCopy call.cpu) .x0 off off := by
  obtain ⟨input, _, _, stack, _, _, memory, _⟩ := call.before_copy_pointer
  have offset : (BitVec.ofNat 12 off).zeroExtend 64 = BitVec.ofNat 64 off :=
    snapshotOffset_normalized off (by omega)
  constructor
  · intro i
    have bound : off + 8 * i.val + 8 ≤ 64 := by have := i.isLt; omega
    have original := caller_region_read _ _ call.input.valid call.input.read (off + 8 * i.val) 8 bound
    rw [snapshotSrc, input, offset, BitVec.add_assoc, ← BitVec.ofNat_add, memory, frameMem]
    exact writeWords_canRead _ _ _ 12 _ 8 original
  · intro i
    have bound : off + 8 * i.val + 8 ≤ 224 := by have := i.isLt; omega
    have original := (call.stack_access (off + 8 * i.val) 8 bound).2
    rw [snapshotDst, stack, offset, BitVec.add_assoc, ← BitVec.ofNat_add, memory, frameMem,
      writeWords_canWrite]
    exact original

def afterLow (s : Arm64.State) := runDecoded (copyBlock 0#12) (beforeCopy s)

theorem Invocation.second_snapshot_grants {base : Addr} (call : Invocation base) :
    CoordinateSnapshotGrant (afterLow call.cpu) .x0 32 32 := by
  have first := copyBlock_effect (beforeCopy call.cpu) 0 (call.first_snapshot_grants 0 (by decide))
  have second := call.first_snapshot_grants 32 (by decide)
  constructor
  · intro i
    change (runDecoded (copyBlock 0#12) (beforeCopy call.cpu)).mem.canRead _ _ = _
    have read := second.read i
    rw [snapshotSrc, show (afterLow call.cpu).readReg64 .x0 = _ from first.input, first.memory, copyAsWords]
    exact writeWords_canRead _ _ _ 4 _ 8 read
  · intro i
    change (runDecoded (copyBlock 0#12) (beforeCopy call.cpu)).mem.canWrite _ _ = _
    have write := second.write i
    rw [snapshotDst, show (afterLow call.cpu).readReg64 .x15 = _ from first.locals, first.memory, copyAsWords,
      writeWords_canWrite]
    exact write

end Crypto.Ed25519.ScalarReduce.ARM64
