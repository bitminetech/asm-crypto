import Proofs.KzgShiftVals.ARMInvocation

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses addWithCarry64_add canRead_write64 canWrite_write64)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells decodedEvents decodedEvents_append)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

def seeded (s : State) : State := runDecoded seedPower s

private def cursors (s : State) (source : Word) : State :=
  ((s.writeReg64 .x11 source).writeReg64 .x12 s.sp).setPC (s.pc + 12#64)

private theorem setup_cursors (s : State) (source : Word)
    (address : s.pc + BitVec.ofNat 64 (arm64OneOffset - 40 - 0x2c) + 40#64 = source) :
    runDecoded (seedPower.take 3) s = cursors s source := by
  simp [seedPower, cursors, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, addWithCarry64_add,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setPC, State.advancePC,
    RegFile.read, RegFile.write, Reg.x11, Reg.x12, address, BitVec.add_assoc]
  funext r
  split <;> simp_all

private def loadedPair (s : State) (off : Word) : State :=
  ((s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x11 + off))).writeReg64 .x10
    (s.mem.read64 (s.readReg64 .x11 + off + 8#64))).advancePC

private theorem load_pair (s : State) (off : Word)
    (first : s.mem.canRead (s.readReg64 .x11 + off) 8 = true)
    (second : s.mem.canRead (s.readReg64 .x11 + off + 8#64) 8 = true) :
    execute (.ldp .W64 false .x9 .x10 (.Offset .x11 off)) s = loadedPair s off := by
  change s.mem.canRead (s.regs.read 11#5 + off) 8 = true at first
  change s.mem.canRead (s.regs.read 11#5 + off + 8#64) 8 = true at second
  simp [loadedPair, execute, execInstWithSvc, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, first, second, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
    Reg.x11, Memory.readSized, MemWidth.bytes]

private def storedPair (s : State) (off : Word) : State :=
  (s.setMem ((s.mem.write64 (s.readReg64 .x12 + off) (s.readReg64 .x9)).write64
    (s.readReg64 .x12 + off + 8#64) (s.readReg64 .x10))).advancePC

private theorem store_pair (s : State) (off : Word)
    (first : s.mem.canWrite (s.readReg64 .x12 + off) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x12 + off + 8#64) 8 = true) :
    execute (.stp .W64 .x9 .x10 (.Offset .x12 off)) s = storedPair s off := by
  change s.mem.canWrite (s.regs.read 12#5 + off) 8 = true at first
  change s.mem.canWrite (s.regs.read 12#5 + off + 8#64) 8 = true at second
  simp [storedPair, execute, execInstWithSvc, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, first, second, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
    Reg.x12, Memory.writeSized, MemWidth.bytes]

private theorem cursor_regs (s : State) (source : Word) :
    (cursors s source).readReg64 .x11 = source ∧ (cursors s source).readReg64 .x12 = s.sp := by
  simp [cursors, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write, Reg.x11, Reg.x12]

private theorem loaded_regs (s : State) (off : Word) :
    (loadedPair s off).readReg64 .x11 = s.readReg64 .x11 ∧ (loadedPair s off).readReg64 .x12 = s.readReg64 .x12 := by
  simp [loadedPair, State.readReg64, State.writeReg64, State.advancePC,
    RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12]

private theorem stored_reg (s : State) (off : Word) (r : Reg) :
    (storedPair s off).readReg64 r = s.readReg64 r := by
  cases r <;> rfl

private def seedState (s : State) (source : Word) : State :=
  let a := cursors s source
  let first := storedPair (loadedPair a 0) 0
  let second := storedPair (loadedPair first 16) 16
  (second.writeReg64 .x22 0#64).advancePC

structure SeedGrants (s : State) (source : Word) : Prop where
  read : ∀ i : Fin 4, s.mem.canRead (source + BitVec.ofNat 64 (8 * i.val)) 8 = true
  write : ∀ i : Fin 4, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true

def seedTrace (pc stack source : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, stack, stack, []⟩,
   ⟨pc + 4#64, pc + 8#64, stack, stack, []⟩,
   ⟨pc + 8#64, pc + 12#64, stack, stack, []⟩,
   ⟨pc + 12#64, pc + 16#64, stack, stack, [⟨false, source, 8⟩, ⟨false, source + 8#64, 8⟩]⟩,
   ⟨pc + 16#64, pc + 20#64, stack, stack, [⟨true, stack, 8⟩, ⟨true, stack + 8#64, 8⟩]⟩,
   ⟨pc + 20#64, pc + 24#64, stack, stack, [⟨false, source + 16#64, 8⟩, ⟨false, source + 24#64, 8⟩]⟩,
   ⟨pc + 24#64, pc + 28#64, stack, stack, [⟨true, stack + 16#64, 8⟩, ⟨true, stack + 24#64, 8⟩]⟩,
   ⟨pc + 28#64, pc + 32#64, stack, stack, []⟩]

private theorem seed_exec (s : State) (source : Word) (grants : SeedGrants s source)
    (address : s.pc + BitVec.ofNat 64 (arm64OneOffset - 40 - 0x2c) + 40#64 = source) :
    seeded s = seedState s source ∧ decodedEvents seedPower s = seedTrace s.pc s.sp source := by
  let a := cursors s source
  let l := loadedPair a 0
  let b := storedPair l 0
  let l' := loadedPair b 16
  let b' := storedPair l' 16
  have start := cursor_regs s source
  have src : b.readReg64 .x11 = source :=
    (stored_reg l 0 .x11).trans ((loaded_regs a 0).1.trans start.1)
  have dst : l.readReg64 .x12 = s.sp := (loaded_regs a 0).2.trans start.2
  have dst' : l'.readReg64 .x12 = s.sp :=
    (loaded_regs b 16).2.trans ((stored_reg l 0 .x12).trans dst)
  have one : BitVec.ofNat 64 (8 * (1 : Fin 4).val) = 8#64 := by decide +kernel
  have three : BitVec.ofNat 64 (8 * (3 : Fin 4).val) = 16#64 + 8#64 := by decide +kernel
  have readOne := grants.read (1 : Fin 4)
  have writeOne := grants.write (1 : Fin 4)
  have readThree := grants.read (3 : Fin 4)
  have writeThree := grants.write (3 : Fin 4)
  rw [one] at readOne writeOne
  rw [three] at readThree writeThree
  have firstLoad := load_pair a 0 (by rw [start.1]; exact grants.read 0)
    (by rw [start.1]; change s.mem.canRead (source + 0#64 + 8#64) 8 = true; rw [BitVec.add_zero]; exact readOne)
  have firstStore := store_pair l 0 (by rw [dst]; exact grants.write 0)
    (by rw [dst]; change s.mem.canWrite (s.sp + 0#64 + 8#64) 8 = true; rw [BitVec.add_zero]; exact writeOne)
  have secondLoad := load_pair b 16
    (by rw [src]; exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ (grants.read 2)))
    (by rw [src]; exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ (by simpa only [BitVec.add_assoc] using readThree)))
  have secondStore := store_pair l' 16
    (by rw [dst']; exact (canWrite_write64 _ _ _ _ _).trans ((canWrite_write64 _ _ _ _ _).trans (grants.write 2)))
    (by rw [dst']; exact (canWrite_write64 _ _ _ _ _).trans ((canWrite_write64 _ _ _ _ _).trans (by simpa only [BitVec.add_assoc] using writeThree)))
  have split : seedPower = seedPower.take 3 ++ seedPower.drop 3 := (List.take_append_drop _ _).symm
  constructor
  · unfold seeded
    conv_lhs => rw [split, run_append, setup_cursors s source address]
    change execute (.moveWide .W64 .MOVZ .x22 0 0) (execute (.stp .W64 .x9 .x10 (.Offset .x12 16))
      (execute (.ldp .W64 false .x9 .x10 (.Offset .x11 16)) (execute (.stp .W64 .x9 .x10 (.Offset .x12 0))
        (execute (.ldp .W64 false .x9 .x10 (.Offset .x11 0)) a)))) = _
    rw [firstLoad, firstStore, secondLoad, secondStore]
    rfl
  · rw [split, decodedEvents_append, setup_cursors s source address]
    have front : decodedEvents (seedPower.take 3) s = (seedTrace s.pc s.sp source).take 3 := by
      simp [seedPower, seedTrace, decodedEvents, instructionObservation, dataAccesses,
        execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
        State.readReg64, State.writeReg64, State.setPC, State.advancePC, BitVec.add_assoc]
    rw [front]
    change (seedTrace s.pc s.sp source).take 3 ++ decodedEvents
      [.ldp .W64 false .x9 .x10 (.Offset .x11 0), .stp .W64 .x9 .x10 (.Offset .x12 0),
       .ldp .W64 false .x9 .x10 (.Offset .x11 16), .stp .W64 .x9 .x10 (.Offset .x12 16),
       .moveWide .W64 .MOVZ .x22 0 0] a = _
    simp only [execute] at firstLoad firstStore secondLoad secondStore
    have aPC : a.pc = s.pc + 12#64 := rfl
    have lPC : l.pc = s.pc + 16#64 := by change (s.pc + 12#64) + 4#64 = _; rw [BitVec.add_assoc]; rfl
    have bPC : b.pc = s.pc + 20#64 := by change l.pc + 4#64 = _; rw [lPC, BitVec.add_assoc]; rfl
    have l'PC : l'.pc = s.pc + 24#64 := by change b.pc + 4#64 = _; rw [bPC, BitVec.add_assoc]; rfl
    have b'PC : b'.pc = s.pc + 28#64 := by change l'.pc + 4#64 = _; rw [l'PC, BitVec.add_assoc]; rfl
    have sa : a.sp = s.sp := rfl
    have sl : l.sp = s.sp := rfl
    have sb : b.sp = s.sp := rfl
    have sl' : l'.sp = s.sp := rfl
    have sb' : b'.sp = s.sp := rfl
    have original : a.readReg64 .x11 = source := start.1
    dsimp only [l, b, l', b'] at firstLoad firstStore secondLoad secondStore lPC bPC l'PC b'PC sl sb sl' sb' src dst dst'
    simp only [decodedEvents, instructionObservation, firstLoad, firstStore, secondLoad, secondStore, dataAccesses]
    simp [seedTrace, aPC, lPC, bPC, l'PC, b'PC, sa, sl, sb, sl', sb', original, src, dst, dst',
      AddrMode.baseReg, evalAddrMode, BitVec.add_assoc, execInstWithSvc, State.writeReg,
      State.writeReg64, State.advancePC]
    have last : b'.pc + 4#64 = s.pc + 32#64 := by rw [b'PC, BitVec.add_assoc]; rfl
    exact ⟨⟨lPC, sl⟩, ⟨lPC, bPC, sl, sb, dst⟩, ⟨bPC, l'PC, sb, sl', src⟩,
      ⟨l'PC, b'PC, sl', sb', dst'⟩, ⟨b'PC, last, sb'⟩⟩

theorem seed_events (s : State) (source : Word) (grants : SeedGrants s source)
    (address : s.pc + BitVec.ofNat 64 (arm64OneOffset - 40 - 0x2c) + 40#64 = source) :
    decodedEvents seedPower s = seedTrace s.pc s.sp source :=
  (seed_exec s source grants address).2

private theorem seed_memory (s : State) (source : Word)
    (validSource : (⟨source, 32⟩ : Region).Valid)
    (validStack : (⟨s.sp, 32⟩ : Region).Valid)
    (separate : (⟨s.sp, 32⟩ : Region).Disjoint ⟨source, 32⟩) :
    (seedState s source).mem = writeLimbs s.mem s.sp (readLimbs s.mem source) := by
  let before := writeWords s.mem s.sp (wordAt (readLimbs s.mem source)) 2
  have input (i : Nat) (fits : i + 8 ≤ 32) :
      before.read64 (source + BitVec.ofNat 64 i) = s.mem.read64 (source + BitVec.ofNat 64 i) := by
    apply read64_eq_of_cells
    intro n
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have atSource : (⟨source, 32⟩ : Region).Contains (source + BitVec.ofNat 64 (i + n.val)) :=
      caller_region_contains_offset _ validSource _ (by change i + n.val < 32; omega)
    have offStack := fun inside => separate _ ⟨inside, atSource⟩
    have outside : 32 ≤ (source + BitVec.ofNat 64 (i + n.val) - s.sp).toNat :=
      caller_outside_delta _ validStack _ offStack
    exact writeWords_outside _ _ _ 2 _ (by omega)
  have third := input 16 (by decide)
  have fourth := input 24 (by decide)
  have formula : (seedState s source).mem =
      (before.write64 (s.sp + 16#64) (before.read64 (source + 16#64))).write64 (s.sp + 24#64)
        (before.read64 (source + 24#64)) := by
    simp (config := {decide := true}) [seedState, loadedPair, storedPair, cursors, before, writeWords, wordAt, readLimbs,
      State.setPC, State.setMem, State.advancePC, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read, Reg.x9, Reg.x10, Reg.x11, Reg.x12, BitVec.add_assoc]
  rw [formula, third, fourth]
  simp [before, writeLimbs, writeWords, wordAt, readLimbs, BitVec.add_assoc]

structure Seeded (s t : State) (source : Word) : Prop where
  pc : t.pc = s.pc + 32#64
  stack : t.sp = s.sp
  live : t.status = s.status
  index : t.readReg64 .x22 = 0#64
  values : t.readReg64 .x19 = s.readReg64 .x19
  count : t.readReg64 .x20 = s.readReg64 .x20
  factor : t.readReg64 .x21 = s.readReg64 .x21
  memory : t.mem = writeLimbs s.mem s.sp (readLimbs s.mem source)

theorem seed_fields (s : State) (source : Word) (grants : SeedGrants s source)
    (address : s.pc + BitVec.ofNat 64 (arm64OneOffset - 40 - 0x2c) + 40#64 = source)
    (validSource : (⟨source, 32⟩ : Region).Valid) (validStack : (⟨s.sp, 32⟩ : Region).Valid)
    (separate : (⟨s.sp, 32⟩ : Region).Disjoint ⟨source, 32⟩) : Seeded s (seeded s) source := by
  rw [(seed_exec s source grants address).1]
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, seed_memory s source validSource validStack separate⟩ <;>
    simp (config := {decide := true}) [seedState, loadedPair, storedPair, cursors, State.setPC, State.setMem,
      State.advancePC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read,
      Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x19, Reg.x20, Reg.x21, Reg.x22, BitVec.add_assoc]

end Crypto.Kzg.ShiftVals.ARM64
