import Proofs.HKDFSHA256.ARM64ExpandProfileCode
import Proofs.HKDFSHA256.ARM64ExpandLoop
import Proofs.HKDFSHA256.MemoryFrame
import Proofs.HMACSHA256.ARM64Bounds

namespace Crypto.HKDFSHA256.ARM64

open Crypto.Reference Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64
open Crypto.ARM64.CallFrame (State)
open EthLib.Cryptography.Hash

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem ProfileExpandCaller.finish_block {fast os base s b prk info length authority}
    (c : ProfileExpandCaller fast os base s b prk info length authority)
    (room : ExpandRoom b info length) (ready : State)
    (prior : GrantsPreserved s.mem ready.cpu.mem) (images : ExpandImages fast os base ready.cpu.mem) (iteration : Nat)
    (pc : ready.cpu.pc = routineAddress base expand + 0x180#64) (sp : ready.cpu.sp = localStack s)
    (live : ready.cpu.status = .Running) (scratch : ready.cpu.readReg64 .x21 = b.scratch.base)
    (keyAt : ∀ i : Fin 64, ready.cpu.mem.read8 (localStack s + 96#64 + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec)
    (encoded : EncodedByteList ready.cpu.mem (b.scratch.base + 8#64) (hkdfBlockInner prk info iteration b.scratch.bytes)) :
    ∃ out obs, ProfileExpandPath fast os base authority (expandBorrowScope fast os base b) ready obs out ∧ ExpandImages fast os base out.cpu.mem ∧
      out.cpu.pc = routineAddress base expand + 0x190#64 ∧ out.cpu.sp = localStack s ∧ out.cpu.status = .Running ∧
      (∀ i : Fin 10, out.cpu.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
        ready.cpu.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val)))) ∧
      (∀ i : Fin (Hkdf.block prk.bytes info.bytes (iteration + 1)).size,
        out.cpu.mem.read8 (localStack s + 160#64 + BitVec.ofNat 64 i.val) =
          (Hkdf.block prk.bytes info.bytes (iteration + 1))[i.val]!.toBitVec) ∧
      MemoryFrame (fun p => (regionSlice b.stack 0 (expandLower fast)).Contains p ∨
        (regionSlice b.stack (expandLower fast + 160) 32).Contains p) ready.cpu.mem out.cpu.mem ∧
      ∃ bodyOut, ∃ body : ProfileFinishBody fast os (expandProfileFinishBase base)
          ⟨enteredState (finishArguments base ready.cpu) 224#64, ready.fpcr⟩ bodyOut
          (hkdfBlockInner prk info iteration b.scratch.bytes) (hmacKey prk),
        obs = rangeEvents expand 0x180 4 ready.cpu ++ (ProfileFinishBody.trace (s := ⟨finishArguments base ready.cpu, ready.fpcr⟩) body) := by
  let current := ready.cpu
  let called := finishArguments base current
  let start : State := ⟨called, ready.fpcr⟩
  let inner := hkdfBlockInner prk info iteration b.scratch.bytes
  have args := profile_expand_range pc (by decide) images.wrapper
    (by decide +kernel) (expand_finish_arguments base current pc) live
  have calledSp : called.sp = localStack s := sp
  have input : called.readReg64 .x0 = b.scratch.base + 8#64 := congrArg (· + 8#64) scratch
  have keyPtr : called.readReg64 .x1 = (expandProfileKey s).base := congrArg (· + 96#64) sp
  have dest : called.readReg64 .x2 = localStack s + 160#64 := congrArg (· + 160#64) sp
  have before := images.localSteps args.1
  obtain ⟨result, bodyOut, body, ran, proved, frame, _⟩ :=
    c.run_finish start inner (hmacKey prk) ⟨calledSp, input, keyPtr, dest, rfl⟩ live
      (hkdfBlockInner_layout _ _ _ _ room.scratch) (Nat.le_refl _)
      (hkdfBlockInner_hash_length _ _ _ _ c.data.infoLength)
      encoded keyAt (prior.trans args.1.entry_grants) before.finish before.sha
  let out := result.cpu
  have retSp := proved.stack
  have retPc := proved.pc
  have running := proved.live
  have saved := proved.saved
  have digest := proved.digest
  have slotEq : ∀ i : Fin 10, savedRegister (2 + i.val) = .gpr (BitVec.ofNat 5 (19 + i.val)) := by decide +kernel
  have keep (i : Fin 10) :
      out.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) = current.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) := by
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
    simp [start, called, finishArguments, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.lr,
      differs 0 (by decide) (.inl (by decide)), differs 1 (by decide) (.inl (by decide)),
      differs 2 (by decide) (.inl (by decide)), differs 30 (by decide) (.inr (by decide)),
      differs 31 (by decide) (.inr (by decide))]
  let work := regionSlice b.stack 0 (expandLower fast)
  let mac := regionSlice b.stack (expandLower fast + 160) 32
  have stackEq : profileFinishWorkspace fast called = work := by
    change Crypto.HMACSHA256.stackRegion called.sp (expandLower fast) = _
    rw [expand_frame_finish_workspace fast s called calledSp, ← c.stackEq]
  have macEq : finishMac called = mac := by
    rw [show finishMac called = ⟨called.readReg64 .x2, 32⟩ from rfl, dest]
    exact (c.localSlice 160 32).symm
  have stable (p : Addr) (outside : ¬ b.stack.Contains p) : out.mem.cells p = called.mem.cells p := by
    apply frame
    · intro h
      exact outside (regionSlice_inside _ _ _ c.valid.stack (by rw [c.stackBytes]; unfold expandFrameBytes; omega) p
        (show work.Contains p from stackEq ▸ h))
    · intro h
      exact outside (regionSlice_inside _ _ _ c.valid.stack (by rw [c.stackBytes]; unfold expandFrameBytes; omega) p
        (show mac.Contains p from macEq ▸ h))
  have after := before.kept c.shaValid (fun p code => stable p (fun h => c.stackNotCode h code))
  refine ⟨result, _, (ProfileExpandPath.localSteps args.1 images.wrapper).append ran, after, retPc, retSp.trans calledSp,
    running, keep, ?_, ?_, bodyOut, body, rfl⟩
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
    simp only [memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map,
      show start.cpu.readReg64 .x2 = localStack s + 160#64 from dest] at vector
    exact vector.trans ((congrArg UInt8.toBitVec byte).symm.trans target)
  · intro p outside
    change ¬ (work.Contains p ∨ mac.Contains p) at outside
    rw [← stackEq, ← macEq] at outside
    exact frame p (fun h => outside (.inl h)) (fun h => outside (.inr h))

end Crypto.HKDFSHA256.ARM64
