import Proofs.KzgRootsOfUnity.Qualified.ARMProduct
import Proofs.Poly1305.ARM64MacTraceModel

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses addWithCarry64_add canRead_write64)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrInverse (encodeValue encode_one)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open EthLib.Cryptography.Bls (Fr)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

def oneTableAddress (base : Word) : Word := base + BitVec.ofNat 64 arm64OneOffset

private def firstAddresses (s : State) (source : Word) : State :=
  ((s.writeReg64 .x11 source).writeReg64 .x12 (s.readReg64 .x19)).setPC (s.pc + 12#64)

private theorem first_addresses (s : State) (source : Word)
    (placement : s.pc + BitVec.ofNat 64 (arm64OneOffset - 40 - 0x98) + 40#64 = source) :
    runDecoded (setFirst.take 3) s = firstAddresses s source := by
  simp [setFirst, firstAddresses, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setPC, State.advancePC,
    RegFile.read, RegFile.write, Reg.x11, Reg.x12, Reg.x19, addWithCarry64_add, placement, BitVec.add_assoc]
  funext i
  split <;> simp_all

private theorem load_pair (s : State) (off : Word)
    (first : s.mem.canRead (s.readReg64 .x11 + off) 8 = true)
    (second : s.mem.canRead (s.readReg64 .x11 + off + 8#64) 8 = true) :
    execute (.ldp .W64 false .x9 .x10 (.Offset .x11 off)) s =
      (((s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x11 + off))).writeReg64 .x10
        (s.mem.read64 (s.readReg64 .x11 + off + 8#64)))).advancePC := by
  change s.mem.canRead (s.regs.read 11#5 + off) 8 = true at first
  change s.mem.canRead (s.regs.read 11#5 + off + 8#64) 8 = true at second
  simp [execute, execInstWithSvc, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, first, second, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
    Reg.x11, Memory.readSized, MemWidth.bytes]

private theorem store_table_pair (s : State) (off : Word)
    (first : s.mem.canWrite (s.readReg64 .x12 + off) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x12 + off + 8#64) 8 = true) :
    execute (.stp .W64 .x9 .x10 (.Offset .x12 off)) s =
      (s.setMem ((s.mem.write64 (s.readReg64 .x12 + off) (s.readReg64 .x9)).write64
        (s.readReg64 .x12 + off + 8#64) (s.readReg64 .x10))).advancePC := by
  change s.mem.canWrite (s.regs.read 12#5 + off) 8 = true at first
  change s.mem.canWrite (s.regs.read 12#5 + off + 8#64) 8 = true at second
  simp [execute, execInstWithSvc, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, first, second, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
    Reg.x12, Memory.writeSized, MemWidth.bytes]

private def loadTablePair (s : State) (off : Word) : State :=
  ((s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x11 + off))).writeReg64 .x10
    (s.mem.read64 (s.readReg64 .x11 + off + 8#64))).advancePC

private def writeTablePair (s : State) (off : Word) : State :=
  (s.setMem ((s.mem.write64 (s.readReg64 .x12 + off) (s.readReg64 .x9)).write64
    (s.readReg64 .x12 + off + 8#64) (s.readReg64 .x10))).advancePC

private def firstStart (s : State) (source : Word) : State :=
  let a := firstAddresses s source
  let b := writeTablePair (loadTablePair a 0) 0
  let c := writeTablePair (loadTablePair b 16) 16
  (c.writeReg64 .x21 1#64).advancePC

private theorem first_address_fields (s : State) (source : Word) :
    (firstAddresses s source).readReg64 .x11 = source ∧
      (firstAddresses s source).readReg64 .x12 = s.readReg64 .x19 := by
  simp [firstAddresses, State.readReg64, State.readReg, State.writeReg64, State.writeReg,
    State.setPC, RegFile.read, RegFile.write, Reg.x11, Reg.x12]

private theorem load_preserves (s : State) (offset : Word) :
    (loadTablePair s offset).readReg64 .x11 = s.readReg64 .x11 ∧
      (loadTablePair s offset).readReg64 .x12 = s.readReg64 .x12 := by
  simp [loadTablePair, State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC,
    RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12]

private theorem write_preserves (s : State) (offset : Word) (r : Reg) :
    (writeTablePair s offset).readReg64 r = s.readReg64 r := by
  cases r <;> rfl

structure FirstGrants (s : State) (source : Word) : Prop where
  readable : ∀ i : Fin 4, s.mem.canRead (source + BitVec.ofNat 64 (8 * i.val)) 8 = true
  writable : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x19 + BitVec.ofNat 64 (8 * i.val)) 8 = true

private def tableTrace (pc stack dest source : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, stack, stack, []⟩,
   ⟨pc + 4#64, pc + 8#64, stack, stack, []⟩,
   ⟨pc + 8#64, pc + 12#64, stack, stack, []⟩,
   ⟨pc + 12#64, pc + 16#64, stack, stack, [⟨false, source, 8⟩, ⟨false, source + 8#64, 8⟩]⟩,
   ⟨pc + 16#64, pc + 20#64, stack, stack, [⟨true, dest, 8⟩, ⟨true, dest + 8#64, 8⟩]⟩,
   ⟨pc + 20#64, pc + 24#64, stack, stack, [⟨false, source + 16#64, 8⟩, ⟨false, source + 24#64, 8⟩]⟩,
   ⟨pc + 24#64, pc + 28#64, stack, stack, [⟨true, dest + 16#64, 8⟩, ⟨true, dest + 24#64, 8⟩]⟩,
   ⟨pc + 28#64, pc + 32#64, stack, stack, []⟩]

set_option maxRecDepth 8192 in
private theorem first_effect_with_trace (s : State) (source : Word) (grant : FirstGrants s source)
    (placement : s.pc + BitVec.ofNat 64 (arm64OneOffset - 40 - 0x98) + 40#64 = source) :
    runDecoded setFirst s = firstStart s source ∧
      decodedEvents setFirst s = tableTrace s.pc s.sp (s.readReg64 .x19) source := by
  let a := firstAddresses s source
  let aLoad := loadTablePair a 0
  let b := writeTablePair aLoad 0
  let bLoad := loadTablePair b 16
  let c := writeTablePair bLoad 16
  have field := first_address_fields s source
  have a0 : a.mem.canRead (a.readReg64 .x11 + 0#64) 8 = true := by
    rw [field.1]
    exact grant.readable 0
  have a1 : a.mem.canRead (a.readReg64 .x11 + 0#64 + 8#64) 8 = true := by
    rw [field.1]
    simpa using grant.readable 1
  have aDest : aLoad.readReg64 .x12 = s.readReg64 .x19 :=
    (load_preserves a 0).2.trans field.2
  have aw0 : aLoad.mem.canWrite (aLoad.readReg64 .x12 + 0#64) 8 = true := by
    rw [aDest]
    exact grant.writable 0
  have aw1 : aLoad.mem.canWrite (aLoad.readReg64 .x12 + 0#64 + 8#64) 8 = true := by
    rw [aDest]
    simpa using grant.writable 1
  have bSrc : b.readReg64 .x11 = source :=
    (write_preserves aLoad 0 .x11).trans ((load_preserves a 0).1.trans field.1)
  have b0 : b.mem.canRead (b.readReg64 .x11 + 16#64) 8 = true := by
    rw [bSrc]
    change (((s.mem.write64 _ _).write64 _ _).canRead (source + 16#64) 8 = true)
    exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ (grant.readable 2))
  have b1 : b.mem.canRead (b.readReg64 .x11 + 16#64 + 8#64) 8 = true := by
    rw [bSrc]
    change (((s.mem.write64 _ _).write64 _ _).canRead (source + 16#64 + 8#64) 8 = true)
    exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ (by simpa [BitVec.add_assoc] using grant.readable 3))
  have bDest : bLoad.readReg64 .x12 = s.readReg64 .x19 :=
    (load_preserves b 16).2.trans ((write_preserves aLoad 0 .x12).trans aDest)
  have bw0 : bLoad.mem.canWrite (bLoad.readReg64 .x12 + 16#64) 8 = true := by
    rw [bDest]
    simpa [bLoad, b, writeTablePair, aLoad, loadTablePair, a, firstAddresses] using grant.writable 2
  have bw1 : bLoad.mem.canWrite (bLoad.readReg64 .x12 + 16#64 + 8#64) 8 = true := by
    rw [bDest]
    simpa [bLoad, b, writeTablePair, aLoad, loadTablePair, a, firstAddresses, BitVec.add_assoc] using grant.writable 3
  have initial :=  first_addresses s source placement
  have split : setFirst = setFirst.take 3 ++ setFirst.drop 3 := (List.take_append_drop _ _).symm
  have al : execute (.ldp .W64 false .x9 .x10 (.Offset .x11 0)) a = aLoad := load_pair a 0 a0 a1
  have aw : execute (.stp .W64 .x9 .x10 (.Offset .x12 0)) aLoad = b := store_table_pair aLoad 0 aw0 aw1
  have bl : execute (.ldp .W64 false .x9 .x10 (.Offset .x11 16)) b = bLoad := load_pair b 16 b0 b1
  have bw : execute (.stp .W64 .x9 .x10 (.Offset .x12 16)) bLoad = c := store_table_pair bLoad 16 bw0 bw1
  constructor
  · conv_lhs => rw [split, Crypto.Poly1305.ARM64.run_append, initial]
    change execute (Crypto.X25519.Mul.ARM64.movz .x21 1) (execute (.stp .W64 .x9 .x10 (.Offset .x12 16))
      (execute (.ldp .W64 false .x9 .x10 (.Offset .x11 16)) (execute (.stp .W64 .x9 .x10 (.Offset .x12 0))
        (execute (.ldp .W64 false .x9 .x10 (.Offset .x11 0)) a)))) = _
    rw [al, aw, bl, bw]
    rfl
  · rw [split, decodedEvents_append, initial]
    have aPc : a.pc = s.pc + 12#64 := rfl
    have alPc : aLoad.pc = s.pc + 16#64 := by
      change s.pc + 12#64 + 4#64 = _
      rw [BitVec.add_assoc]
      rfl
    have bPc : b.pc = s.pc + 20#64 := by
      change s.pc + 12#64 + 4#64 + 4#64 = _
      simp only [BitVec.add_assoc]
      rfl
    have blPc : bLoad.pc = s.pc + 24#64 := by
      change s.pc + 12#64 + 4#64 + 4#64 + 4#64 = _
      simp only [BitVec.add_assoc]
      rfl
    have cPc : c.pc = s.pc + 28#64 := by
      change s.pc + 12#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
      simp only [BitVec.add_assoc]
      rfl
    have front : decodedEvents (setFirst.take 3) s = (tableTrace s.pc s.sp (s.readReg64 .x19) source).take 3 := by
      simp [setFirst, tableTrace, decodedEvents, instructionObservation, dataAccesses, execInstWithSvc,
        execAddSubImm, evalAddSub, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
        State.setPC, State.advancePC, BitVec.add_assoc]
    rw [front]
    simp only [show setFirst.drop 3 =
      [.ldp .W64 false .x9 .x10 (.Offset .x11 0), .stp .W64 .x9 .x10 (.Offset .x12 0),
       .ldp .W64 false .x9 .x10 (.Offset .x11 16), .stp .W64 .x9 .x10 (.Offset .x12 16),
       Crypto.X25519.Mul.ARM64.movz .x21 1] from rfl]
    change (tableTrace s.pc s.sp (s.readReg64 .x19) source).take 3 ++ decodedEvents
      [.ldp .W64 false .x9 .x10 (.Offset .x11 0), .stp .W64 .x9 .x10 (.Offset .x12 0),
       .ldp .W64 false .x9 .x10 (.Offset .x11 16), .stp .W64 .x9 .x10 (.Offset .x12 16),
       Crypto.X25519.Mul.ARM64.movz .x21 1] a = _
    simp only [execute] at al aw bl bw
    simp only [decodedEvents, instructionObservation, al, aw, bl, bw, dataAccesses]
    have aSrc : a.readReg64 .x11 = source := field.1
    have aSp : a.sp = s.sp := rfl
    have alSp : aLoad.sp = s.sp := rfl
    have bSp : b.sp = s.sp := rfl
    have blSp : bLoad.sp = s.sp := rfl
    have cSp : c.sp = s.sp := rfl
    simp [tableTrace, aPc, alPc, bPc, blPc, cPc, aSp, alSp, bSp, blSp, cSp,
      AddrMode.baseReg, evalAddrMode, aSrc, aDest, bSrc, bDest, BitVec.add_assoc,
      Crypto.X25519.Mul.ARM64.movz, execInstWithSvc, State.writeReg,
      State.writeReg64, State.advancePC]

open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.Kzg.FrInverse (oneWords one_words_value)
open Crypto.P256.ModAdd.ARM64 (wordAt)

private theorem read_after_two {m : Memory} {dest src : Word} (destValid : (⟨dest, 32⟩ : Region).Valid)
    (srcValid : (⟨src, 32⟩ : Region).Valid)
    (separate : (⟨dest, 32⟩ : Region).Disjoint ⟨src, 32⟩) (off : Nat) (fits : off + 8 ≤ 32) :
    (writeWords m dest (wordAt (readLimbs m src)) 2).read64 (src + BitVec.ofNat 64 off) =
      m.read64 (src + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let p := src + BitVec.ofNat 64 (off + i.val)
  have sourceContains : (⟨src, 32⟩ : Region).Contains p :=
    caller_region_contains_offset _ srcValid _ (by change off + i.val < 32; have := i.isLt; omega)
  have outside : ¬(⟨dest, 32⟩ : Region).Contains p := fun inside => separate p ⟨inside, sourceContains⟩
  have delta := caller_outside_delta _ destValid p outside
  exact writeWords_outside _ _ _ 2 p (by change 32 ≤ (p - dest).toNat at delta; omega)

set_option maxRecDepth 8192 in
private theorem first_memory (s : State) (source : Word)
    (destValid : (⟨s.readReg64 .x19, 32⟩ : Region).Valid) (sourceValid : (⟨source, 32⟩ : Region).Valid)
    (separate : (⟨s.readReg64 .x19, 32⟩ : Region).Disjoint ⟨source, 32⟩) :
    (firstStart s source).mem = writeLimbs s.mem (s.readReg64 .x19) (readLimbs s.mem source) := by
  let dest := s.readReg64 .x19
  let m := s.mem
  let front := writeWords m dest (wordAt (readLimbs m source)) 2
  have next0 : front.read64 (source + 16#64) = m.read64 (source + 16#64) :=
    read_after_two destValid sourceValid separate 16 (by decide)
  have next1 : front.read64 (source + 24#64) = m.read64 (source + 24#64) :=
    read_after_two destValid sourceValid separate 24 (by decide)
  have stateMemory : (firstStart s source).mem =
      (front.write64 (dest + 16#64) (front.read64 (source + 16#64))).write64
        (dest + 24#64) (front.read64 (source + 24#64)) := by
    simp (config := {decide := true}) [firstStart, firstAddresses, loadTablePair, writeTablePair,
      front, dest, m, readLimbs, wordAt, writeWords, State.readReg64, State.readReg, State.writeReg,
      State.writeReg64, State.setMem, State.advancePC, State.setPC, RegFile.read, RegFile.write,
      Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x19, Reg.x21, BitVec.add_assoc]
  rw [stateMemory, next0, next1]
  simp [front, writeLimbs, writeWords, readLimbs, wordAt, dest, m]

structure FirstFacts (base : Word) (s out : State) : Prop where
  path : ∃ events, events.length = 8 ∧ LinkedExecution (imageAt base) s events out
  canonical : LinkedExecution (imageAt base) s (decodedEvents setFirst s) out
  pc : out.pc = base + 0xb8#64
  stack : out.sp = s.sp
  live : out.status = .Running
  destination : out.readReg64 .x19 = s.readReg64 .x19
  order : out.readReg64 .x20 = s.readReg64 .x20
  index : out.readReg64 .x21 = 1#64
  value : (readLimbs out.mem (s.readReg64 .x19)).value =
    Crypto.Kzg.FrInverse.radix % Crypto.Kzg.FrSub.modulus
  frame : ∀ q, ¬(⟨s.readReg64 .x19, 32⟩ : Region).Contains q → out.mem.cells q = s.mem.cells q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem first_table {base : Word} {s : State} (pc : s.pc = base + 0x98#64)
    (live : s.status = .Running) (loaded : (imageAt base .roots).CodeLoaded s.mem)
    (grant : FirstGrants s (oneTableAddress base))
    (destValid : (⟨s.readReg64 .x19, 32⟩ : Region).Valid)
    (sourceValid : (⟨oneTableAddress base, 32⟩ : Region).Valid)
    (separate : (⟨s.readReg64 .x19, 32⟩ : Region).Disjoint ⟨oneTableAddress base, 32⟩)
    (literal : readLimbs s.mem (oneTableAddress base) = oneWords) :
    FirstFacts base s (runDecoded setFirst s) := by
  have placement : s.pc + BitVec.ofNat 64 (arm64OneOffset - 40 - 0x98) + 40#64 = oneTableAddress base := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have effect := (first_effect_with_trace s (oneTableAddress base) grant placement).1
  have awake : (runDecoded setFirst s).status = .Running := by rw [effect]; exact live
  obtain ⟨events, replay⟩ := fragment_replay fragment_starts.2.2.2.2.2.2.1 pc loaded awake
  have events_eq := replay.decoded_events
  rw [events_eq] at replay
  have canonical := replay_linked (imageAt := imageAt base) (routine := Code.roots) replay
    (checkStraightLine_permitted fragment_starts.2.2.2.2.2.2.1)
  have memory := (congrArg State.mem effect).trans (first_memory s (oneTableAddress base) destValid sourceValid separate)
  refine ⟨⟨_, replay.event_count.trans (by rfl), canonical⟩, canonical, ?_, ?_, awake, ?_, ?_, ?_, ?_, ?_⟩
  · rw [effect]
    simp [firstStart, firstAddresses, loadTablePair, writeTablePair, State.writeReg64, State.writeReg,
      State.setMem, State.advancePC, State.setPC, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x21,
      pc, BitVec.add_assoc]
  · rw [effect]; rfl
  · rw [effect]
    simp [firstStart, firstAddresses, loadTablePair, writeTablePair, State.readReg64, State.readReg,
      State.writeReg64, State.writeReg, State.setMem, State.advancePC, State.setPC, RegFile.read, RegFile.write,
      Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x19, Reg.x21]
  · rw [effect]
    simp [firstStart, firstAddresses, loadTablePair, writeTablePair, State.readReg64, State.readReg,
      State.writeReg64, State.writeReg, State.setMem, State.advancePC, State.setPC, RegFile.read, RegFile.write,
      Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x20, Reg.x21]
  · rw [effect]
    simp [firstStart, State.readReg64, State.writeReg64, State.writeReg, State.advancePC,
      RegFile.read, RegFile.write, Reg.x21]
  · rw [memory, literal, limbs_written, one_words_value]
  · intro q outside
    rw [memory, writeLimbs]
    exact writeWords_outside _ _ _ 4 q (caller_outside_delta _ destValid q outside)

theorem first_events {base : Word} {s t : State}
    (aPc : s.pc = base + 0x98#64) (bPc : t.pc = base + 0x98#64)
    (stack : s.sp = t.sp) (table : s.readReg64 .x19 = t.readReg64 .x19)
    (a : FirstGrants s (oneTableAddress base)) (b : FirstGrants t (oneTableAddress base)) :
    decodedEvents setFirst s = decodedEvents setFirst t := by
  have placement (u : State) (pc : u.pc = base + 0x98#64) :
      u.pc + BitVec.ofNat 64 (arm64OneOffset - 40 - 0x98) + 40#64 = oneTableAddress base := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  rw [(first_effect_with_trace s _ a (placement s aPc)).2,
    (first_effect_with_trace t _ b (placement t bPc)).2, aPc, bPc, stack, table]

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
