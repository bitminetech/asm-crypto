import Proofs.KzgFrFromU64.ARMCall
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.Kzg.FrFromU64.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode decodedEvents decodedEvents_append save_code_events
  enteredState frameEnterEvents enter_code)

private def literalEvents (pc stack : Word) : List InstructionObservation :=
  let address := stack - 32#64
  [⟨pc, pc + 4#64, stack, address, []⟩,
   ⟨pc + 4#64, pc + 8#64, address, address, [⟨true, address, 8⟩, ⟨true, address + 8#64, 8⟩]⟩,
   ⟨pc + 8#64, pc + 12#64, address, address, [⟨true, address + 16#64, 8⟩, ⟨true, address + 24#64, 8⟩]⟩,
   ⟨pc + 12#64, pc + 16#64, address, address, []⟩,
   ⟨pc + 16#64, pc + 20#64, address, address, []⟩,
   ⟨pc + 20#64, pc + 24#64, address, address, []⟩]

private theorem observed_step (i : Arm64.Instr) (s t : State) (finished : runDecoded [i] s = t) :
    instructionObservation i s = ⟨s.pc, t.pc, s.sp, t.sp, dataAccesses i s⟩ :=
  congrArg (fun u : State => (⟨s.pc, u.pc, s.sp, u.sp, dataAccesses i s⟩ : InstructionObservation)) finished

private theorem observed_cons (i : Arm64.Instr) (tail : List Arm64.Instr) (s t : State)
    (done : runDecoded [i] s = t) :
    decodedEvents (i :: tail) s = instructionObservation i s :: decodedEvents tail t :=
  congrArg (fun u => instructionObservation i s :: decodedEvents tail u) done

set_option maxRecDepth 8000 in
private theorem locate_events (s : State) :
    decodedEvents [.adr false .x2 (BitVec.ofNat 64 (arm64R2Offset - 72 - 44)),
      .addSubImm .W64 .ADD .x2 .x2 72 false] s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩, ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩] := by
  simp [decodedEvents, instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64,
    Crypto.ARM64.Imported.addWithCarry64_add, BitVec.add_assoc]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem literal_events (s : State) (aligned : (argumentAddress s) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 4, s.mem.canWrite (argumentAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents prepareOperands s = literalEvents s.pc s.sp := by
  let a : Arm64.Instr := .addSubImm .W64 .SUB .sp .sp 32 false
  let c : Arm64.Instr := .stp .W64 .x1 .xzr (.Offset .sp 0)
  let d : Arm64.Instr := .stp .W64 .xzr .xzr (.Offset .sp 16)
  let e : Arm64.Instr := .addSubImm .W64 .ADD .x1 .sp 0 false
  let start := (s.writeReg64 .sp (argumentAddress s)).setPC (s.pc + 4)
  let first := (start.setMem ((start.mem.write64 (start.sp + 0) (start.readReg64 .x1)).write64
    (start.sp + 0 + 8) (start.readReg64 .xzr))).setPC (start.pc + 4)
  let second := (first.setMem ((first.mem.write64 (first.sp + 16) (first.readReg64 .xzr)).write64
    (first.sp + 16 + 8) (first.readReg64 .xzr))).setPC (first.pc + 4)
  let last := (second.writeReg64 .x1 second.sp).setPC (second.pc + 4)
  have startSp : start.sp = argumentAddress s := rfl
  have startMem : start.mem = s.mem := rfl
  have firstAlignment : start.spAligned = true := by simpa [Arm64.State.spAligned, startSp] using aligned
  have w0 : start.mem.canWrite (start.sp + 0) 8 = true := by simpa [startMem, startSp] using write 0
  have w1 : start.mem.canWrite (start.sp + 0 + 8) 8 = true := by simpa [startMem, startSp] using write 1
  have w2 : first.mem.canWrite (first.sp + 16) 8 = true := by
    change (((start.mem.write64 _ _).write64 _ _).canWrite (start.sp + 16) 8 = true)
    simpa [startMem, startSp] using write 2
  have w3 : first.mem.canWrite (first.sp + 16 + 8) 8 = true := by
    change (((start.mem.write64 _ _).write64 _ _).canWrite (start.sp + 16 + 8) 8 = true)
    simpa [startMem, startSp, BitVec.add_assoc] using write 3
  have enter : runDecoded [a] s = start := allocate s
  have pair1 : runDecoded [c] start = first := store_pair _ _ _ _ firstAlignment w0 w1
  have pair2 : runDecoded [d] first = second := store_pair _ _ _ _ firstAlignment w2 w3
  have ptr : runDecoded [e] second = last := move_address second
  change decodedEvents [a, c, d, e, .adr false .x2 (BitVec.ofNat 64 (arm64R2Offset - 72 - 44)),
    .addSubImm .W64 .ADD .x2 .x2 72 false] s = _
  rw [observed_cons _ _ _ _ enter, observed_cons _ _ _ _ pair1,
    observed_cons _ _ _ _ pair2, observed_cons _ _ _ _ ptr, observed_step _ _ _ enter,
    observed_step _ _ _ pair1, observed_step _ _ _ pair2, observed_step _ _ _ ptr, locate_events]
  have zero (v : Word) : v + (0 : Word) = v := BitVec.add_zero v
  simp (config := {decide := true}) only [a, c, d, e, dataAccesses, Arm64.evalAddrMode,
    Arm64.MemWidth.bytes, Arm64.State.readReg64, decodedEvents, start, start, first, second, last,
    Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.setMem, argumentAddress,
    literalEvents, BitVec.add_assoc, BitVec.add_zero, zero]
  rfl

theorem prefix_events {base : Word} {nativeScope : State → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    decodedEvents beforeCall c.cpu =
    frameEnterEvents base c.cpu.sp 96#64 ++ literalEvents (base + 28#64) (c.cpu.sp - 96#64) := by
  have g := c.entryGrants
  let u := enteredState c.cpu 96#64
  have address : argumentAddress u = locals c.cpu := by
    change c.cpu.sp - 96#64 - 32#64 = c.cpu.sp - 128#64
    rw [BitVec.sub_sub]
    rfl
  have writable (i : Fin 4) : u.mem.canWrite (argumentAddress u + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [address]
    simpa [u, enteredState, Crypto.HMACSHA256.ARM64.frameMem, Arm64.State.setPC, Arm64.State.writeReg64,
      Arm64.State.setMem] using g.localWrite i
  have alignment : (argumentAddress u) &&& 15#64 = 0#64 := by rw [address]; exact g.localsAligned
  have atLiteral : u.pc = base + 28#64 := congrArg (· + 28#64) c.pc
  change decodedEvents (saveCode 96#64 ++ prepareOperands) c.cpu = _
  rw [decodedEvents_append, save_code_events _ _ g.stackAligned g.savedAligned g.saved,
    enter_code _ _ g.stackAligned g.savedAligned g.saved]
  change frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++ decodedEvents prepareOperands u = _
  rw [literal_events u alignment writable, atLiteral, c.pc]
  rfl


end Crypto.Kzg.FrFromU64.ARM64
