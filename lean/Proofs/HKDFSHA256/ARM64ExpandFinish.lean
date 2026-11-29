import Proofs.HKDFSHA256.ARM64ExpandLoop
import Proofs.HKDFSHA256.MemoryFrame
import Proofs.HMACSHA256.ARM64Bounds

namespace Crypto.HKDFSHA256.ARM64

open Crypto.Reference Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution finishStepBound finish_body_step_bound finish_execution_from_caller
  finishWorkspace finishMac savedRegister routineAddress rangeEvents FinishBody enteredState)
open EthLib.Cryptography.Hash

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem ExpandCall.finish_block {base s b prk info length ready events} (c : ExpandCall base s b prk info length)
    (room : ExpandRoom b info length) (prior : LinkedExecution base s events ready) (iteration : Nat)
    (pc : ready.pc = routineAddress base expand + 0x180#64) (sp : ready.sp = localStack s)
    (live : ready.status = .Running) (scratch : ready.readReg64 .x21 = b.scratch.base)
    (keyAt : ∀ i : Fin 64, ready.mem.read8 (localStack s + 96#64 + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec)
    (encoded : EncodedByteList ready.mem (b.scratch.base + 8#64) (hkdfBlockInner prk info iteration b.scratch.bytes)) :
    ∃ out obs, LinkedExecution base ready obs out ∧
      obs.length ≤ 4 + finishStepBound (hkdfBlockInner prk info iteration b.scratch.bytes).bytes.size ∧
      out.pc = routineAddress base expand + 0x190#64 ∧ out.sp = localStack s ∧ out.status = .Running ∧
      (∀ i : Fin 10, out.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
        ready.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val)))) ∧
      (∀ i : Fin (Hkdf.block prk.bytes info.bytes (iteration + 1)).size,
        out.mem.read8 (localStack s + 160#64 + BitVec.ofNat 64 i.val) =
          (Hkdf.block prk.bytes info.bytes (iteration + 1))[i.val]!.toBitVec) ∧
      MemoryFrame (fun p => (regionSlice b.stack 0 640).Contains p ∨ (regionSlice b.stack 800 32).Contains p)
        ready.mem out.mem ∧
      ∃ bodyOut, ∃ body : FinishBody base (enteredState (finishArguments base ready) 224#64) bodyOut
        (hkdfBlockInner prk info iteration b.scratch.bytes) (hmacKey prk),
        obs = rangeEvents expand 0x180 4 ready ++ body.nativeTrace := by
  let called := finishArguments base ready
  let inner := hkdfBlockInner prk info iteration b.scratch.bytes
  have args := expand_range pc (by decide) (prior.keeps_code _ c.executable)
    (by decide +kernel) (expand_finish_arguments base ready pc) live
  have through := prior.append args.1
  have calledSp : called.sp = localStack s := sp
  have input : called.readReg64 .x0 = b.scratch.base + 8#64 := congrArg (· + 8#64) scratch
  have keyPtr : called.readReg64 .x1 = localStack s + 96#64 := congrArg (· + 96#64) sp
  have dest : called.readReg64 .x2 = localStack s + 160#64 := congrArg (· + 160#64) sp
  have innerEncoded : EncodedByteList called.mem (called.readReg64 .x0) inner := by
    rw [input]
    exact encoded
  have keyBytes (i : Fin 64) :
      called.mem.read8 (called.readReg64 .x1 + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec := by
    rw [keyPtr]
    exact keyAt i
  have innerSize : inner.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.data.scratchSize
  obtain ⟨out, actual, ran, retSp, retPc, running, saved, digest, frame, bodyOut, body, trace⟩ :=
    finish_execution_from_caller base called inner (hmacKey prk) (b.scratch.bytes - 8)
      (hkdfBlockInner_layout _ _ _ _ room.scratch) (Nat.le_refl _) innerSize
      (hkdfBlockInner_hash_length _ _ _ _ c.data.infoLength)
      innerEncoded keyBytes (c.finish_resources through calledSp input keyPtr dest) rfl live
      (through.keeps_code _ c.shaCode) (through.keeps_code _ c.finishCode)
  have slotEq : ∀ i : Fin 10, savedRegister (2 + i.val) = .gpr (BitVec.ofNat 5 (19 + i.val)) := by decide +kernel
  have keep (i : Fin 10) :
      out.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) = ready.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) := by
    have copied := saved ⟨2 + i.val, by have := i.isLt; omega⟩
    rw [slotEq i] at copied
    apply copied.trans
    have below := i.isLt
    have differs (r : Nat) (bound : r < 32) (off : r < 19 ∨ 28 < r) :
        BitVec.ofNat 5 (19 + i.val) ≠ BitVec.ofNat 5 r := by
      intro same
      have values := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 19 + i.val < 2^5),
        Nat.mod_eq_of_lt (by omega : r < 2^5)] at values
      omega
    simp [called, finishArguments, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.lr,
      differs 0 (by decide) (.inl (by decide)), differs 1 (by decide) (.inl (by decide)),
      differs 2 (by decide) (.inl (by decide)), differs 30 (by decide) (.inr (by decide)),
      differs 31 (by decide) (.inr (by decide))]
  have stackEq : finishWorkspace called = regionSlice b.stack 0 640 := by
    change Crypto.HMACSHA256.stackRegion called.sp 640 = _
    rw [calledSp, c.stack_eq, Crypto.HMACSHA256.stackRegion_slice _ 832 0 640 (by decide)]
    unfold Crypto.HMACSHA256.stackRegion localStack
    rw [BitVec.sub_sub]
    rfl
  have macEq : finishMac called = regionSlice b.stack 800 32 := by
    unfold finishMac
    rw [dest]
    exact (c.local_region 160 32).symm
  refine ⟨out, _, args.1.append ran, ?_, retPc, retSp.trans calledSp, running, keep, ?_, ?_, bodyOut, body, congrArg (_ ++ ·) trace⟩
  · rw [List.length_append, args.2, trace]
    exact Nat.add_le_add_left (finish_body_step_bound body) _
  · intro i
    have lengthEq : (Hkdf.block prk.bytes info.bytes (iteration + 1)).size = 32 :=
      Hmac.hmac_size _ _
    have within : i.val < 32 := by simpa only [lengthEq] using i.isLt
    have vector := congrArg (fun v : Vector (BitVec 8) 32 => v[i.val]) digest
    have byte : (EthLib.Base.packBytes (hmacFinish inner (hmacKey prk)))[i.val]! =
        (hmacFinish inner (hmacKey prk))[i.val] := by
      have valid : i.val < (EthLib.Base.packBytes (hmacFinish inner (hmacKey prk))).size := by
        change i.val < (hmacFinish inner (hmacKey prk)).toArray.size
        simpa only [Vector.size_toArray] using within
      rw [getElem!_pos (EthLib.Base.packBytes (hmacFinish inner (hmacKey prk))) i.val valid]
      rfl
    have target := congrArg (fun a : ByteArray => a[i.val]!.toBitVec)
      (hkdfBlockFinish prk info iteration b.scratch.bytes)
    simp only [memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map, dest] at vector
    exact vector.trans ((congrArg UInt8.toBitVec byte).symm.trans target)
  · intro p outside
    rw [← stackEq, ← macEq] at outside
    exact frame p (fun h => outside (.inl h)) (fun h => outside (.inr h))

end Crypto.HKDFSHA256.ARM64
