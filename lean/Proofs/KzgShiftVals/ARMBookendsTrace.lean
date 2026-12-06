import Proofs.KzgShiftVals.ARMSerial
import Proofs.KzgShiftVals.ARMLoopTrace
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode enteredState enter_code decodedEvents decodedEvents_append
  save_code_events restore_code_events)
open Crypto.Kzg.FrInverse.ARM64 (restore_effect)

private def entryTail : List Instr :=
  [.addSubImm .W64 .SUB .sp .sp 32 false, move .x19 .x0, move .x20 .x1, move .x21 .x2]

private theorem entry_tail_trace {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents entryTail s = decodedEvents entryTail t := by
  simp only [entryTail, decodedEvents, instructionObservation, dataAccesses]
  congr 2 <;> first | exact pc | exact sp |
    simp [execInstWithSvc, execAddSubImm, execLogicalShift, evalAddSub, evalLogical, State.readReg,
      State.writeReg, State.advancePC, State.readReg64, State.writeReg64, move, pc, sp]

private theorem entry_trace {base : Word} {c d : Invocation base} (same : SamePublic c d) :
    decodedEvents enter c.cpu = decodedEvents enter d.cpu := by
  let a := save_grants c
  let b := save_grants d
  have pc := c.pc.trans d.pc.symm
  change decodedEvents (saveCode 96#64 ++ entryTail) c.cpu =
    decodedEvents (saveCode 96#64 ++ entryTail) d.cpu
  rw [decodedEvents_append, decodedEvents_append,
    save_code_events _ _ a.aligned a.saveAligned a.writes, save_code_events _ _ b.aligned b.saveAligned b.writes,
    enter_code _ _ a.aligned a.saveAligned a.writes, enter_code _ _ b.aligned b.saveAligned b.writes, pc, same.stack]
  apply congrArg (_ ++ ·)
  exact entry_tail_trace (congrArg (· + 28#64) pc) (congrArg (· - 96#64) same.stack)

private theorem seed_address {base : Word} (c : Invocation base) :
    (entered c.cpu).pc + BitVec.ofNat 64 (arm64OneOffset - 40 - 0x2c) + 40#64 = (literalArea base).base := by
  rw [(enter_fields c).pc, c.pc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem seed_trace {base : Word} {c d : Invocation base} (same : SamePublic c d) :
    decodedEvents seedPower (entered c.cpu) = decodedEvents seedPower (entered d.cpu) := by
  rw [seed_events _ _ (seed_grants c) (seed_address c), seed_events _ _ (seed_grants d) (seed_address d),
    (enter_fields c).pc, (enter_fields d).pc, c.pc, d.pc, (enter_fields c).stack, (enter_fields d).stack]
  exact congrArg (fun sp => seedTrace (base + 44#64) (sp - 128#64) (literalArea base).base) same.stack

def startTrace (s : State) : List InstructionObservation :=
  decodedEvents enter s ++ decodedEvents seedPower (entered s)

private theorem start_walk {base : Word} (c : Invocation base) :
    LinkedExecution (imageAt base) c.cpu (startTrace c.cpu) (seeded (entered c.cpu)) := by
  have initial : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa only [BitVec.add_zero] using c.pc
  have fields := enter_fields c
  obtain ⟨pre, preReplay, prePath⟩ :=
    wrapper_fragment fragments_checked.1 initial (c.loaded .shift) (fields.live.trans c.live)
  have seed := seed_model c
  have site : (entered c.cpu).pc = base + BitVec.ofNat 64 44 := by rw [fields.pc, c.pc]
  obtain ⟨rest, restReplay, restPath⟩ :=
    wrapper_fragment fragments_checked.2.1 site (prePath.keeps_code (c.loaded .shift))
      (seed.live.trans (fields.live.trans c.live))
  unfold startTrace
  rw [← preReplay.decoded_events, ← restReplay.decoded_events]
  exact prePath.append restPath

theorem start_paired {base : Word} {c d : Invocation base} (same : SamePublic c d) :
    ∃ trace, trace.length = 19 ∧
      LinkedExecution (imageAt base) c.cpu trace (seeded (entered c.cpu)) ∧
      LinkedExecution (imageAt base) d.cpu trace (seeded (entered d.cpu)) ∧
      LoopAt c (seeded (entered c.cpu)) 0 ∧ LoopAt d (seeded (entered d.cpu)) 0 := by
  obtain ⟨_, _, _, left⟩ := starting_loop c
  obtain ⟨_, _, _, right⟩ := starting_loop d
  refine ⟨startTrace c.cpu, ?_, start_walk c, ?_, left, right⟩
  · simp only [startTrace, List.length_append]
    have lengths (ops : List Instr) (s : State) : (decodedEvents ops s).length = ops.length := by
      induction ops generalizing s with
      | nil => rfl
      | cons op rest ih => simp only [decodedEvents, List.length_cons, ih]
    rw [lengths, lengths]
    decide +kernel
  · unfold startTrace
    rw [entry_trace same, seed_trace same]
    exact start_walk d

def endTrace (s : State) : List InstructionObservation := decodedEvents testIndex s ++ decodedEvents leave (tested s)

private theorem end_walk {base : Word} {c : Invocation base} {s : State} (loop : LoopAt c s c.n) :
    LinkedExecution (imageAt base) s (endTrace s) (returned s) := by
  obtain ⟨_, ready⟩ := finish_linked loop
  have head := test_walk loop
  have site : (tested s).pc = base + BitVec.ofNat 64 124 := by
    rw [tested_site loop, if_neg (Nat.lt_irrefl _)]
  obtain ⟨_, replay, path⟩ := wrapper_fragment fragments_checked.2.2.2.2.2.2.2.2 site
    (head.keeps_code (loop.loaded .shift)) ready.live
  unfold endTrace
  rw [← replay.decoded_events]
  exact head.append path

private theorem leave_trace {base : Word} {c d : Invocation base} {s t : State}
    (same : SamePublic c d) (left : LoopAt c s c.n) (right : LoopAt d t d.n)
    (stack : (tested s).sp = (tested t).sp) :
    decodedEvents leave (tested s) = decodedEvents leave (tested t) := by
  let a := deallocated (tested s)
  let b := deallocated (tested t)
  have readyS := return_grants left
  have readyT := return_grants right
  have site (c : Invocation base) {s : State} (r : LoopAt c s c.n) :
      (tested s).pc = base + 124#64 := by rw [tested_site r, if_neg (Nat.lt_irrefl _)]
  have pc : (tested s).pc = (tested t).pc := (site c left).trans (site d right).symm
  have newPC : a.pc = b.pc := congrArg (· + 4#64) pc
  have newStack : a.sp = b.sp := congrArg (· + 32#64) stack
  have linkA : a.mem.read64 (a.sp + 8#64) = c.cpu.readReg64 .lr := readyS.preserved 1
  have linkB : b.mem.read64 (b.sp + 8#64) = d.cpu.readReg64 .lr := readyT.preserved 1
  have adjust (u : State) : decodedEvents [.addSubImm .W64 .ADD .sp .sp 32 false] u =
      [⟨u.pc, u.pc + 4#64, u.sp, u.sp + 32#64, []⟩] := by
    change [instructionObservation (.addSubImm .W64 .ADD .sp .sp 32 false) u] = _
    have effect := release_effect u
    change execInstWithSvc noSyscalls (.addSubImm .W64 .ADD .sp .sp 32 false) u = deallocated u at effect
    unfold instructionObservation
    rw [effect]
    rfl
  change decodedEvents ([.addSubImm .W64 .ADD .sp .sp 32 false] ++ restoreCode 96#64) (tested s) =
    decodedEvents ([.addSubImm .W64 .ADD .sp .sp 32 false] ++ restoreCode 96#64) (tested t)
  rw [decodedEvents_append, decodedEvents_append, release_effect, release_effect,
    adjust, adjust, restore_code_events _ _ readyS.aligned readyS.readable,
    restore_code_events _ _ readyT.aligned readyT.readable, linkA, linkB, pc, stack, newPC, newStack, same.link]

theorem end_paired {base : Word} {c d : Invocation base} {s t : State}
    (same : SamePublic c d) (left : LoopAt c s c.n) (right : LoopAt d t d.n) :
    ∃ trace, trace.length = 10 ∧ LinkedExecution (imageAt base) s trace (returned s) ∧
      LinkedExecution (imageAt base) t trace (returned t) := by
  have rightAt : LoopAt d t c.n := same.n.symm ▸ right
  have stack := same_stack same left rightAt
  have guards := test_trace same left rightAt stack
  have afterGuard : (tested s).sp = (tested t).sp := by rw [tested_stack, tested_stack, stack]
  refine ⟨endTrace s, ?_, end_walk left, ?_⟩
  · have lengths (ops : List Instr) (s : State) : (decodedEvents ops s).length = ops.length := by
      induction ops generalizing s with
      | nil => rfl
      | cons op rest ih => simp only [decodedEvents, List.length_cons, ih]
    simp only [endTrace, List.length_append, lengths]
    decide +kernel
  · unfold endTrace
    rw [guards, leave_trace same left right afterGuard]
    exact end_walk right

end Crypto.Kzg.ShiftVals.ARM64
