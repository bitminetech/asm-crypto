import Proofs.SHA512Blocks.ARM64OrdinaryPaddingBytes

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word Block State compress)
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock stateWords_injective)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_outside)
open Crypto.SHA512Block.ARM64 (hashAddress inputHash)
open Crypto.SHA512OneShot (encodedLength_outside blockFromBytes readBlock_fromOctets)
open Crypto.Reference.SHA512Blocks (readBlocks compressBlocks)
open Crypto.SHA512OneShot.ARM64 (padBlock padBlock_result padBranch_effect clearIndex clearPrefix_effect)

private theorem belowPadding (p : Word) (i : Fin 64) :
    128 ≤ (p + BitVec.ofNat 64 i.val - (p + 72#64)).toNat := by
  have same (a b : Word) : a + b - (a + 72#64) = b - 72#64 := by
    rw [← BitVec.sub_sub, BitVec.add_comm a b, BitVec.add_sub_cancel]
  rw [same]
  exact (show ∀ i : Fin 64, 128 ≤ (BitVec.ofNat 64 i.val - 72#64).toNat by decide +kernel) i

theorem selectedChain {base : Word} (call : Invocation base) (i : Fin 8) :
    call.finalSelected.mem.read64 (call.view.sp - 304#64 + BitVec.ofNat 64 (8 * i.val)) =
      call.chain.words.get i := by
  let padded := padBlock call.finalStart (call.lengthWord.toNat % 128)
  have geometry := ordinaryPaddingSite call
  have built := padBlock_result call.finalStart call.lengthWord geometry.grants
  have selected := padBranch_effect padded call.lengthWord built.storedCount
  have memory : call.finalSelected.mem = padded.mem := selected.memory
  apply Eq.trans _ (finalStart_chain call i)
  apply read64_eq_of_cells
  intro j
  have fit : 8 * i.val + j.val < 64 := by have := i.isLt; have := j.isLt; omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine (congrArg (fun m : Arm64.Memory => m.cells _) memory).trans (built.outside _ ?_)
  rw [geometry.buffer]
  exact belowPadding _ ⟨_, fit⟩

private theorem hashWords (s : Arm64.State) (i : Fin 8) :
    (inputHash s).words.get i = s.mem.read64 (hashAddress s + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;> rfl

private theorem hashOfWords (s : Arm64.State) (prior : State)
    (same : ∀ i : Fin 8, s.mem.read64 (hashAddress s + BitVec.ofNat 64 (8 * i.val)) = prior.words.get i) :
    inputHash s = prior := by
  apply stateWords_injective
  apply Vector.ext
  intro i hi
  exact (hashWords s ⟨i, hi⟩).trans (same ⟨i, hi⟩)

theorem extraChain {base : Word} (call : Invocation base) (long : 112 ≤ call.lengthWord.toNat % 128) :
    inputHash call.extraEntryState = call.chain := by
  have selected := ordinaryFinalSelection call
  have extra := ordinaryFinalExtra call long
  have atJump := selected.pc.trans (congrArg ((base + 464#64) + ·) (if_neg (Nat.not_lt.mpr long)))
  have memory := (extraEntry_effect call.finalSelected atJump).memory
  apply hashOfWords
  intro i
  have hash : hashAddress call.extraEntryState = call.view.sp - 304#64 := extra.inputs.context
  exact (congrArg (fun q : Word => call.extraEntryState.mem.read64 (q + BitVec.ofNat 64 (8 * i.val))) hash).trans
    ((congrArg (fun m : Arm64.Memory => m.read64 _) memory).trans (selectedChain call i))

private theorem readArrayByte (m : Arm64.Memory) (p : Word) (n j : Nat) (h : j < n) :
    (Crypto.ChaCha20.readBytes m p n).toArray[j]! =
      UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 j)) := by
  have size : (Crypto.ChaCha20.readBytes m p n).toArray.size = n := Vector.size_toArray _
  have fit : j < (Crypto.ChaCha20.readBytes m p n).toArray.size := (congrArg (j < ·) size).mpr h
  refine (getElem!_pos _ j fit).trans ?_
  rw [Vector.getElem_toArray]
  change (Vector.ofFn (fun i : Fin n => UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val))))[j] = _
  exact Vector.getElem_ofFn h

private theorem memoryBlock (m : Arm64.Memory) (p : Word) :
    blockFromBytes m p =
      Crypto.Reference.SHA512Digest.blockAt (Crypto.ChaCha20.readBytes m p 128).toArray 0 := by
  have size : 128 ≤ (Crypto.ChaCha20.readBytes m p 128).toArray.size := le_of_eq (Vector.size_toArray _).symm
  apply readBlock_fromOctets m p _ 0 size
  intro j h
  rw [Nat.zero_add]
  exact (readArrayByte m p 128 j h).symm

private theorem singletonSnapshot (s : Arm64.State) (b : Block)
    (bytes : blockFromBytes s.mem (s.readReg64 .x1) = b) :
    argumentBlocks (snapshot s 1#64) = [b] := by
  have one (m : Arm64.Memory) (p : Word) :
      readBlocks (Crypto.ChaCha20.readBytes m p 128).toArray 1 =
        [Crypto.Reference.SHA512Digest.blockAt (Crypto.ChaCha20.readBytes m p 128).toArray 0] := rfl
  change readBlocks (Crypto.ChaCha20.readBytes s.mem (s.readReg64 .x1) 128).toArray 1 = [b]
  exact (one s.mem (s.readReg64 .x1)).trans
    (congrArg (fun v => [v]) ((memoryBlock s.mem (s.readReg64 .x1)).symm.trans bytes))

theorem ordinaryExtraBlocks {base : Word} (call : Invocation base)
    (long : 112 ≤ call.lengthWord.toNat % 128) :
    argumentBlocks (snapshot call.extraEntryState 1#64) = [firstPadBlock call.message.bytes.data] :=
  singletonSnapshot _ _ (ordinaryExtraBytes call long)

theorem ordinaryLastBlocks {base : Word} (call : Invocation base) :
    argumentBlocks (snapshot call.lastCore 1#64) = [lastPadBlock call.message.bytes.data] :=
  singletonSnapshot _ _ (ordinaryLastBytes call)

theorem afterExtraWords {base : Word} (call : Invocation base) (long : 112 ≤ call.lengthWord.toNat % 128)
    (i : Fin 8) :
    call.afterExtra.mem.read64 (call.view.sp - 304#64 + BitVec.ofNat 64 (8 * i.val)) =
      (compress (firstPadBlock call.message.bytes.data) call.chain).words.get i := by
  have extra := ordinaryFinalExtra call long
  have word := extra.compression.result.hash i
  rw [ordinaryExtraBlocks call long, extraChain call long] at word
  have hash : hashAddress call.extraEntryState = call.view.sp - 304#64 := extra.inputs.context
  refine (congrArg (fun q : Word => call.afterExtra.mem.read64 (q + BitVec.ofNat 64 (8 * i.val))) hash).symm.trans ?_
  exact word

private theorem lengthSiteChain {base : Word} (call : Invocation base) (i : Fin 8) :
    call.lengthSite.mem.read64 (call.view.sp - 304#64 + BitVec.ofNat 64 (8 * i.val)) =
      (if call.lengthWord.toNat % 128 < 112 then call.chain
        else compress (firstPadBlock call.message.bytes.data) call.chain).words.get i := by
  let old := call.afterExtra
  let clear := runDecoded clearIndex old
  let target := call.view.sp - 304#64
  let loc := target + BitVec.ofNat 64 (8 * i.val)
  by_cases short : call.lengthWord.toNat % 128 < 112
  · have same : call.lengthSite = call.finalSelected := if_pos short
    exact (congrArg (fun s : Arm64.State => s.mem.read64 loc) same).trans
      (by simpa only [if_pos short] using selectedChain call i)
  · have long := Nat.le_of_not_gt short
    have extra := ordinaryFinalExtra call long
    have selected := ordinaryFinalSelection call
    have same : call.lengthSite = clearExtraBuffer old := if_neg short
    have buffer : clear.readReg64 .x21 = target + 72#64 := by
      have kept : clear.readReg64 .x21 = old.readReg64 .x21 := (indexEffects old).2.2
      exact kept.trans ((extra.compression.result.registers.regs 21 (by decide)).trans
        ((show call.extraEntryState.readReg64 .x21 = call.finalSelected.readReg64 .x21 from rfl).trans selected.buffer))
    have index : clear.readReg64 .x10 = 0#64 := (indexEffects old).2.1
    have effect := clearPrefix_effect clear index (clearReady old extra.clear) 14 (by decide)
    have size : (clearExtraBuffer old).mem = writeWords old.mem (target + 72#64) (fun _ => 0#64) 14 :=
      effect.memory.trans ((congrArg (fun m => writeWords m (clear.readReg64 .x21) (fun _ => 0#64) 14)
        (indexEffects old).1).trans (congrArg (fun q => writeWords old.mem q (fun _ => 0#64) 14) buffer))
    have preserve : (clearExtraBuffer old).mem.read64 loc = old.mem.read64 loc := by
      apply read64_eq_of_cells
      intro j
      rw [show loc = target + BitVec.ofNat 64 (8 * i.val) from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, size]
      exact writeWords_outside _ _ _ _ _ ((by decide : 8 * 14 ≤ 128).trans
        (belowPadding target ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩))
    exact (congrArg (fun s : Arm64.State => s.mem.read64 loc) same).trans
      (preserve.trans (by simpa only [if_neg short] using afterExtraWords call long i))

theorem ordinaryLastChain {base : Word} (call : Invocation base) :
    inputHash call.lastCore = if call.lengthWord.toNat % 128 < 112 then call.chain
      else compress (firstPadBlock call.message.bytes.data) call.chain := by
  have shape : hashAddress call.lastCore = call.view.sp - 304#64 := (ordinaryLast call).inputs.context
  have geom := ordinaryLengthSite call
  apply hashOfWords
  intro i
  refine (congrArg (fun q : Word => call.lastCore.mem.read64 (q + BitVec.ofNat 64 (8 * i.val))) shape).trans ?_
  apply Eq.trans _ (lengthSiteChain call i)
  apply read64_eq_of_cells
  intro j
  rw [ordinaryLastMemory, geom.buffer, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply encodedLength_outside
  let p := call.view.sp - 304#64
  change 16 ≤ (p + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (p + 184#64)).toNat
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.add_comm p, BitVec.add_sub_cancel]
  exact (show ∀ k : Fin 64, 16 ≤ (BitVec.ofNat 64 k.val - 184#64).toNat by decide +kernel)
    ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

end Crypto.SHA512Blocks.ARM64.Caller
