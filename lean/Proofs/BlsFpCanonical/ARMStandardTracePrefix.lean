import Proofs.BlsFpCanonical.ARMStandardCall
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFpCanonical.ARM64.StandardCall

open Arm64 (State)
open Crypto.Kzg.FrCanonical.ARM64 (move_one move_address store_pair)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode decodedEvents decodedEvents_append save_code_events
  enteredState frameEnterEvents enter_code)

private def literalEvents (pc stack : Word) : List InstructionObservation :=
  let address := stack - 48#64
  [⟨pc, pc + 4#64, stack, address, []⟩,
   ⟨pc + 4#64, pc + 8#64, address, address, []⟩,
   ⟨pc + 8#64, pc + 12#64, address, address, [⟨true, address, 8⟩, ⟨true, address + 8#64, 8⟩]⟩,
   ⟨pc + 12#64, pc + 16#64, address, address, [⟨true, address + 16#64, 8⟩, ⟨true, address + 24#64, 8⟩]⟩,
   ⟨pc + 16#64, pc + 20#64, address, address, [⟨true, address + 32#64, 8⟩, ⟨true, address + 40#64, 8⟩]⟩,
   ⟨pc + 20#64, pc + 24#64, address, address, []⟩,
   ⟨pc + 24#64, pc + 28#64, address, address, []⟩]

private theorem observed_step (i : Arm64.Instr) (s t : State) (finished : runDecoded [i] s = t) :
    instructionObservation i s = ⟨s.pc, t.pc, s.sp, t.sp, dataAccesses i s⟩ :=
  congrArg (fun u : State => (⟨s.pc, u.pc, s.sp, u.sp, dataAccesses i s⟩ : InstructionObservation)) finished

private theorem observed_cons (i : Arm64.Instr) (tail : List Arm64.Instr) (s t : State)
    (done : runDecoded [i] s = t) :
    decodedEvents (i :: tail) s = instructionObservation i s :: decodedEvents tail t :=
  congrArg (fun u => instructionObservation i s :: decodedEvents tail u) done

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem literal_events (s : State) (aligned : (argumentAddress s) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 6, s.mem.canWrite (argumentAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents placeOne s = literalEvents s.pc s.sp := by
  let a : Arm64.Instr := .addSubImm .W64 .SUB .sp .sp 48 false
  let b : Arm64.Instr := .moveWide .W64 .MOVZ .x9 1 0
  let c : Arm64.Instr := .stp .W64 .x9 .xzr (.Offset .sp 0)
  let d : Arm64.Instr := .stp .W64 .xzr .xzr (.Offset .sp 16)
  let e : Arm64.Instr := .stp .W64 .xzr .xzr (.Offset .sp 32)
  let f : Arm64.Instr := .logicalShift .W64 .ORR .x2 .xzr .x1 .LSL 0
  let g : Arm64.Instr := .addSubImm .W64 .ADD .x1 .sp 0 false
  let start := (s.writeReg64 .sp (argumentAddress s)).setPC (s.pc + 4)
  let marked := (start.writeReg64 .x9 1).setPC (start.pc + 4)
  let first := (marked.setMem ((marked.mem.write64 (marked.sp + 0) (marked.readReg64 .x9)).write64
    (marked.sp + 0 + 8) (marked.readReg64 .xzr))).setPC (marked.pc + 4)
  let second := (first.setMem ((first.mem.write64 (first.sp + 16) (first.readReg64 .xzr)).write64
    (first.sp + 16 + 8) (first.readReg64 .xzr))).setPC (first.pc + 4)
  let third := (second.setMem ((second.mem.write64 (second.sp + 32) (second.readReg64 .xzr)).write64
    (second.sp + 32 + 8) (second.readReg64 .xzr))).setPC (second.pc + 4)
  let next := (third.writeReg64 .x2 (third.readReg64 .x1)).setPC (third.pc + 4)
  let last := (next.writeReg64 .x1 next.sp).setPC (next.pc + 4)
  have markedSp : marked.sp = argumentAddress s := rfl
  have markedMem : marked.mem = s.mem := rfl
  have firstAlignment : marked.spAligned = true := by simpa [Arm64.State.spAligned, markedSp] using aligned
  have w0 : marked.mem.canWrite (marked.sp + 0) 8 = true := by simpa [markedMem, markedSp] using write 0
  have w1 : marked.mem.canWrite (marked.sp + 0 + 8) 8 = true := by simpa [markedMem, markedSp] using write 1
  have w2 : first.mem.canWrite (first.sp + 16) 8 = true := by
    change (((marked.mem.write64 _ _).write64 _ _).canWrite (marked.sp + 16) 8 = true)
    simpa [markedMem, markedSp] using write 2
  have w3 : first.mem.canWrite (first.sp + 16 + 8) 8 = true := by
    change (((marked.mem.write64 _ _).write64 _ _).canWrite (marked.sp + 16 + 8) 8 = true)
    simpa [markedMem, markedSp, BitVec.add_assoc] using write 3
  have w4 : second.mem.canWrite (second.sp + 32) 8 = true := by
    change ((((marked.mem.write64 _ _).write64 _ _).write64 _ _).write64 _ _).canWrite
      (marked.sp + 32) 8 = true
    simpa [markedMem, markedSp] using write 4
  have w5 : second.mem.canWrite (second.sp + 32 + 8) 8 = true := by
    change ((((marked.mem.write64 _ _).write64 _ _).write64 _ _).write64 _ _).canWrite
      (marked.sp + 32 + 8) 8 = true
    simpa [markedMem, markedSp, BitVec.add_assoc] using write 5
  have enter : runDecoded [a] s = start := allocate s
  have mark : runDecoded [b] start = marked := move_one start
  have pair1 : runDecoded [c] marked = first := store_pair _ _ _ _ firstAlignment w0 w1
  have pair2 : runDecoded [d] first = second := store_pair _ _ _ _ firstAlignment w2 w3
  have pair3 : runDecoded [e] second = third := store_pair _ _ _ _ firstAlignment w4 w5
  have move : runDecoded [f] third = next := by
    simp [f, next, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.advancePC]
  have ptr : runDecoded [g] next = last := by
    simp [g, last, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPC,
      Arm64.State.advancePC, addWithCarry64_add]
  change decodedEvents [a, b, c, d, e, f, g] s = _
  rw [observed_cons _ _ _ _ enter, observed_cons _ _ _ _ mark, observed_cons _ _ _ _ pair1,
    observed_cons _ _ _ _ pair2, observed_cons _ _ _ _ pair3, observed_cons _ _ _ _ move, observed_cons _ _ _ _ ptr, observed_step _ _ _ enter,
    observed_step _ _ _ mark, observed_step _ _ _ pair1, observed_step _ _ _ pair2, observed_step _ _ _ pair3, observed_step _ _ _ move, observed_step _ _ _ ptr]
  have zero (v : Word) : v + (0 : Word) = v := BitVec.add_zero v
  simp (config := {decide := true}) only [a, b, c, d, e, f, g, dataAccesses, Arm64.evalAddrMode,
    Arm64.MemWidth.bytes, Arm64.State.readReg64, decodedEvents, start, marked, first, second, third, next, last,
    Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.setMem, argumentAddress,
    literalEvents, BitVec.add_assoc, BitVec.add_zero, zero]
  rfl

theorem prefix_events {base : Word} (c : Invocation base) :
    decodedEvents beforeCall c.cpu =
    frameEnterEvents base c.cpu.sp 96#64 ++ literalEvents (base + 28#64) (c.cpu.sp - 96#64) := by
  have g := c.entryGrants
  let u := enteredState c.cpu 96#64
  have address : argumentAddress u = locals c.cpu := by
    change c.cpu.sp - 96#64 - 48#64 = c.cpu.sp - 144#64
    rw [BitVec.sub_sub]
    rfl
  have writable (i : Fin 6) : u.mem.canWrite (argumentAddress u + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [address]
    simpa [u, enteredState, Crypto.HMACSHA256.ARM64.frameMem, Arm64.State.setPC, Arm64.State.writeReg64,
      Arm64.State.setMem] using g.localWrite i
  have alignment : (argumentAddress u) &&& 15#64 = 0#64 := by rw [address]; exact g.localsAligned
  have atLiteral : u.pc = base + 28#64 := congrArg (· + 28#64) c.pc
  change decodedEvents (saveCode 96#64 ++ placeOne) c.cpu = _
  rw [decodedEvents_append, save_code_events _ _ g.stackAligned g.savedAligned g.saved,
    enter_code _ _ g.stackAligned g.savedAligned g.saved]
  change frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++ decodedEvents placeOne u = _
  rw [literal_events u alignment writable, atLiteral, c.pc]
  rfl


end Crypto.BlsFpCanonical.ARM64.StandardCall
