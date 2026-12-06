import Proofs.Ed25519PublicKey.ARM64PowerRoundBindings

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_canWrite read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords nthWord)
open Crypto.Reference.SHA512Block (Word)
open EthLib.Base.ByteOrder (ofLE)

def powerSeedSource (inputFirst : Bool) : Arm64.Reg := if inputFirst then .x0 else .x1

private def powerBaseCopy (inputFirst : Bool) : List Arm64.Instr := [
  .ldp .W64 false .x9 .x10 (.Offset (powerSeedSource inputFirst) 0),
  .ldp .W64 false .x11 .x12 (.Offset (powerSeedSource inputFirst) 16),
  .stp .W64 .x9 .x10 (.Offset .sp 0), .stp .W64 .x11 .x12 (.Offset .sp 16)]

private def powerOneStore : List Arm64.Instr := [
  .moveWide .W64 .MOVZ .x9 1#16 0, .stp .W64 .x9 .xzr (.Offset .sp 32),
  .stp .W64 .xzr .xzr (.Offset .sp 48)]

private def powerPointerMoves (inputFirst : Bool) : List Arm64.Instr := [
  .logicalShift .W64 .ORR .x19 .xzr (if inputFirst then .x2 else .x0) .LSL 0,
  .logicalShift .W64 .ORR .x21 .xzr (if inputFirst then .x1 else .x2) .LSL 0]

private def powerCounter := Arm64.Instr.moveWide .W64 .MOVZ .x20 254#16 0

def powerSeedCode (inputFirst : Bool) : List Arm64.Instr :=
  powerPointerMoves inputFirst ++ powerBaseCopy inputFirst ++ powerOneStore ++ [powerCounter]

structure PowerSeedAccess (s : Arm64.State) (inputFirst : Bool := false) : Prop where
  aligned : s.spAligned = true
  read : ∀ i : Fin 4, s.mem.canRead (s.readReg64 (powerSeedSource inputFirst) + BitVec.ofNat 64 (8 * i.val)) 8 = true
  write : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true

private def oneWords : Words := ⟨1#64, 0#64, 0#64, 0#64⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem powerBaseCopied (inputFirst : Bool) (s : Arm64.State) (ready : PowerSeedAccess s inputFirst) :
    let out := runDecoded (powerBaseCopy inputFirst) s
    out.sp = s.sp ∧
      out.mem = storeWords s.mem s.sp (readWords s.mem (s.readReg64 (powerSeedSource inputFirst))) := by
  cases inputFirst <;>
    next =>
      have aligned := ready.aligned
      unfold Arm64.State.spAligned at aligned
      have r0 := ready.read 0
      have r1 := ready.read 1
      have r2 := ready.read 2
      have r3 := ready.read 3
      have w0 := ready.write 0
      have w1 := ready.write 1
      have w2 := ready.write 2
      have w3 := ready.write 3
      simp (config := {decide := true}) [powerSeedSource, Arm64.State.readReg64, Arm64.RegFile.read, BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3
      constructor <;> simp (config := {decide := true}) [powerBaseCopy, powerSeedSource, runDecoded, readWords, storeWords,
        Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.evalAddrMode,
        Arm64.State.spAligned, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
        Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg,
        Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
        Arm64.Memory.readSized, Arm64.Memory.writeSized, aligned, r0, r1, r2, r3, w0, w1, w2, w3,
        BitVec.add_assoc]

set_option maxRecDepth 8192 in
private theorem oneStored (s : Arm64.State) (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + 32#64) 8 = true) (w1 : s.mem.canWrite (s.sp + 40#64) 8 = true)
    (w2 : s.mem.canWrite (s.sp + 48#64) 8 = true) (w3 : s.mem.canWrite (s.sp + 56#64) 8 = true) :
    let out := runDecoded powerOneStore s
    out.sp = s.sp ∧ out.mem = storeWords s.mem (s.sp + 32#64) oneWords := by
  unfold Arm64.State.spAligned at aligned
  constructor <;>
    simp (config := {decide := true}) [powerOneStore, oneWords, runDecoded, storeWords,
      Arm64.execInstWithSvc, Arm64.execStp, Arm64.execMoveWide, Arm64.evalAddrMode,
      Arm64.State.spAligned, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg,
      Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Memory.writeSized, BitVec.add_assoc, aligned, w0, w1, w2, w3]

private theorem pointerMoves_preserve (inputFirst : Bool) (s : Arm64.State) :
    let moved := runDecoded (powerPointerMoves inputFirst) s
    moved.sp = s.sp ∧ moved.mem = s.mem ∧
      moved.readReg64 (powerSeedSource inputFirst) = s.readReg64 (powerSeedSource inputFirst) := by
  cases inputFirst <;> exact ⟨rfl, rfl, rfl⟩

private theorem pointerMoves_access (inputFirst : Bool) (s : Arm64.State) (access : PowerSeedAccess s inputFirst) :
    PowerSeedAccess (runDecoded (powerPointerMoves inputFirst) s) inputFirst := by
  obtain ⟨sp, mem, source⟩ := pointerMoves_preserve inputFirst s
  exact ⟨by unfold Arm64.State.spAligned; rw [sp]; exact access.aligned,
    fun i => by rw [mem, source]; exact access.read i,
    fun i => by rw [mem, sp]; exact access.write i⟩

private theorem oneWord_value : ofLE oneWords.bytes = 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerSeed_memory (inputFirst : Bool) (s : Arm64.State) (access : PowerSeedAccess s inputFirst) :
    let ready := runDecoded (powerSeedCode inputFirst) s
    ready.sp = s.sp ∧
      ready.mem = storeWords (storeWords s.mem s.sp (readWords s.mem (s.readReg64 (powerSeedSource inputFirst)))) (s.sp + 32#64) oneWords := by
  let moved := runDecoded (powerPointerMoves inputFirst) s
  let copied := runDecoded (powerBaseCopy inputFirst) moved
  let one := runDecoded powerOneStore copied
  have copy := powerBaseCopied inputFirst moved (pointerMoves_access inputFirst s access)
  obtain ⟨movedSP, movedMem, movedSource⟩ := pointerMoves_preserve inputFirst s
  have sp : copied.sp = s.sp := copy.1.trans movedSP
  have placed : copied.mem =
      storeWords s.mem s.sp (readWords s.mem (s.readReg64 (powerSeedSource inputFirst))) :=
    copy.2.trans (by rw [movedSP, movedMem, movedSource])
  have canWrite (i : Fin 8) : copied.mem.canWrite (copied.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [sp, placed]
    have words : storeWords s.mem s.sp (readWords s.mem (s.readReg64 (powerSeedSource inputFirst))) =
        writeWords s.mem s.sp (nthWord (readWords s.mem (s.readReg64 (powerSeedSource inputFirst)))) 4 := by
      simp [storeWords, writeWords, nthWord]
    rw [words, writeWords_canWrite]
    exact access.write i
  have copyAlign : copied.spAligned = true := by unfold Arm64.State.spAligned; rw [sp]; exact access.aligned
  have effect := oneStored copied copyAlign (canWrite 4) (canWrite 5) (canWrite 6) (canWrite 7)
  have running : runDecoded (powerSeedCode inputFirst) s = runDecoded [powerCounter] one := by
    simp only [powerSeedCode, run_append]
    rfl
  have counterSP : (runDecoded [powerCounter] one).sp = one.sp := rfl
  have counterMem : (runDecoded [powerCounter] one).mem = one.mem := rfl
  refine ⟨(congrArg Arm64.State.sp running).trans (counterSP.trans (effect.1.trans sp)), ?_⟩
  exact (congrArg Arm64.State.mem running).trans (counterMem.trans (effect.2.trans
    (congrArg₂ (fun m p => storeWords m (p + 32#64) oneWords) placed sp)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerSeed_initial (inputFirst : Bool) (s : Arm64.State) (access : PowerSeedAccess s inputFirst) :
    let ready := runDecoded (powerSeedCode inputFirst) s
    ofLE (powerAccumulator ready) = 1 ∧ powerInput ready = fieldAt s (s.readReg64 (powerSeedSource inputFirst)) := by
  let copied := storeWords s.mem s.sp (readWords s.mem (s.readReg64 (powerSeedSource inputFirst)))
  have effect := powerSeed_memory inputFirst s access
  have endSP := effect.1
  have endMem : (runDecoded (powerSeedCode inputFirst) s).mem = storeWords copied (s.sp + 32#64) oneWords := effect.2
  constructor
  · unfold powerAccumulator fieldAt
    rw [endSP, endMem, readStoredWords]
    exact oneWord_value
  · unfold powerInput fieldAt
    rw [endSP, endMem]
    have intact : readWords (storeWords copied (s.sp + 32#64) oneWords) s.sp = readWords copied s.sp := by
      have writes : storeWords copied (s.sp + 32#64) oneWords =
          writeWords copied (s.sp + 32#64) (nthWord oneWords) 4 := by
        simp [storeWords, writeWords, nthWord]
      have word (off : Nat) (fits : off ≤ 24) :
          (storeWords copied (s.sp + 32#64) oneWords).read64 (s.sp + BitVec.ofNat 64 off) =
            copied.read64 (s.sp + BitVec.ofNat 64 off) := by
        apply read64_eq_of_cells
        intro j
        rw [writes]
        apply writeWords_outside
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, shifted_delta, BitVec.toNat_sub]
        have small : (BitVec.ofNat 64 (off + j.val)).toNat = off + j.val :=
          Nat.mod_eq_of_lt (by have := j.isLt; omega)
        rw [small]
        change 32 ≤ (2^64 - 32 + (off + j.val)) % 2^64
        rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]
        omega
      have low : (storeWords copied (s.sp + 32#64) oneWords).read64 s.sp = copied.read64 s.sp := by
        simpa using word 0 (by decide)
      unfold readWords
      have midLow : (storeWords copied (s.sp + 32#64) oneWords).read64 (s.sp + 8) =
          copied.read64 (s.sp + 8) := word 8 (by decide)
      have midHigh : (storeWords copied (s.sp + 32#64) oneWords).read64 (s.sp + 16) =
          copied.read64 (s.sp + 16) := word 16 (by decide)
      have high : (storeWords copied (s.sp + 32#64) oneWords).read64 (s.sp + 24) =
          copied.read64 (s.sp + 24) := word 24 (by decide)
      rw [low, midLow, midHigh, high]
    rw [intact, show copied = _ from rfl, readStoredWords]

theorem powerSetup_memory (s : Arm64.State) (access : PowerSeedAccess s) :
    let ready := runDecoded powerSetup s
    ready.sp = s.sp ∧
      ready.mem = storeWords (storeWords s.mem s.sp (readWords s.mem (s.readReg64 .x1))) (s.sp + 32#64) oneWords :=
  powerSeed_memory false s access

theorem powerSetup_initial (s : Arm64.State) (access : PowerSeedAccess s) :
    let ready := runDecoded powerSetup s
    ofLE (powerAccumulator ready) = 1 ∧ powerInput ready = fieldAt s (s.readReg64 .x1) :=
  powerSeed_initial false s access

theorem powerStoreWords_outside (mem : Arm64.Memory) (a p : Word) (words : Words)
    (apart : 32 ≤ (p - a).toNat) : (storeWords mem a words).cells p = mem.cells p := by
  have writes : storeWords mem a words = writeWords mem a (nthWord words) 4 := by
    simp [storeWords, writeWords, nthWord]
  rw [writes]
  exact writeWords_outside _ _ _ 4 _ apart

theorem powerSetup_keepsAbove (s : Arm64.State) (access : PowerSeedAccess s)
    (off : Nat) (above : 64 ≤ off) (limit : off ≤ 1024) :
    let addr := s.sp + BitVec.ofNat 64 off
    (runDecoded powerSetup s).mem.cells addr = s.mem.cells addr := by
  let p := s.sp + BitVec.ofNat 64 off
  have index : (BitVec.ofNat 64 off).toNat = off := Nat.mod_eq_of_lt (by omega)
  have outsideOne : 32 ≤ (p - (s.sp + 32#64)).toNat := by
    unfold p
    rw [shifted_delta, BitVec.toNat_sub, index]
    change 32 ≤ (2^64 - 32 + off) % 2^64
    rw [show 2^64 - 32 + off = 2^64 + (off - 32) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  have outsideBase : 32 ≤ (p - s.sp).toNat := by
    unfold p
    rw [address_delta, index]
    omega
  change (runDecoded powerSetup s).mem.cells p = s.mem.cells p
  rw [(powerSetup_memory s access).2, powerStoreWords_outside _ _ _ _ outsideOne,
    powerStoreWords_outside _ _ _ _ outsideBase]

end Crypto.Ed25519.PublicKey.ARM64
