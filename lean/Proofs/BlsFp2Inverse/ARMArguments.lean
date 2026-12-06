import Proofs.BlsFp2Inverse.ARMInvocation

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64 (call_observation_public)
open Crypto.Poly1305.ARM64 (Replay addImm)
open Crypto.ARM64.Imported (instructionObservation dataAccesses)

structure Pointers (origin present : State) : Prop where
  input : present.readReg64 .x20 = (layout origin).input
  output : present.readReg64 .x19 = (layout origin).output
  stack : present.sp = (layout origin).temporary

theorem captured_pointers {s out : State} (h : Captured s out) : Pointers s out :=
  ⟨h.input, h.output, h.stack⟩

theorem Pointers.resolve {origin present : State} (h : Pointers origin present) (slot : Slot)
    (tracked : slot.tracked) : resolved present slot = (slot.area (layout origin)).base := by
  cases slot <;> rcases tracked with rfl | rfl
  all_goals
    simp only [resolved, baseRegister, byteOffset, Slot.area, regionSlice, inputArea, outputArea,
      temporaryArea, h.input, h.output]
  all_goals first | rfl | rw [show present.readReg64 .sp = present.sp from rfl, h.stack] <;> rfl

theorem argument_address {origin present : State} (held : Pointers origin present) (site : Site)
    (reg : Reg) (slot : Slot) (tracked : slot.tracked)
    (argument : (reg, slot) ∈ List.zip [Reg.x0, .x1, .x2] site.arguments) :
    (entered site present).readReg64 reg = (slot.area (layout origin)).base := by
  have localAddress := List.all_eq_true.mp (arguments_effect site present).registers _ argument
  exact (eq_of_beq localAddress).trans (held.resolve slot tracked)

theorem entered_pointers {origin present : State} (held : Pointers origin present) (site : Site) :
    Pointers origin (entered site present) := by
  have e := arguments_effect site present
  exact ⟨e.input.trans held.input, e.output.trans held.output, e.stack.trans held.stack⟩

theorem invertNorm_args {origin present : State} (held : Pointers origin present) :
    (entered .invertNorm present).readReg64 .x0 = (layout origin).output ∧
      (entered .invertNorm present).readReg64 .x1 = (layout origin).temporary := by
  have output := argument_address held .invertNorm .x0 (.output 0) (by decide) (by exact List.Mem.head _)
  have temporary := argument_address held .invertNorm .x1 (.temporary 0) (by decide) (by exact List.Mem.tail _ (List.Mem.head _))
  exact ⟨by simpa [Slot.area, outputArea, regionSlice] using output,
    by simpa [Slot.area, temporaryArea, regionSlice] using temporary⟩

def prefixTrace (site : Site) (s : State) : List Crypto.ARM64.Imported.InstructionObservation :=
  decodedEvents (arguments site) s ++ [instructionObservation (call site) (runDecoded (arguments site) s)]

theorem prefix_trace_run {base : Address} {s : State} (site : Site)
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset site))
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    Crypto.ARM64.Linked.LinkedExecution (imageAt base) s (prefixTrace site s) (entered site s) := by
  let args := runDecoded (arguments site) s
  have effect := arguments_effect site s
  have liveArgs : args.status = .Running := by
    have same : (entered site s).status = args.status := by
      unfold entered call
      rw [Crypto.Poly1305.ARM64.call_state]
      rfl
    exact same.symm.trans (effect.live.trans live)
  obtain ⟨trace, replay, head⟩ := wrapper_fragment (args_checked site) pc loaded liveArgs
  have branch := arm_call site (argument_pc site pc) (head.keeps_code loaded) liveArgs
  have walk := head.append branch
  rw [replay.decoded_events] at walk
  exact walk

theorem prefix_run {base : Address} {s : State} (site : Site)
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset site))
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, Crypto.ARM64.Linked.LinkedExecution (imageAt base) s events (entered site s) :=
  ⟨_, prefix_trace_run site pc loaded live⟩

private def quiet (pc sp : Word) : Crypto.ARM64.Imported.InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, []⟩

private theorem args_events (site : Site) (s : State) :
    decodedEvents (arguments site) s =
      (List.range (arguments site).length).map (fun i => quiet (s.pc + BitVec.ofNat 64 (i * 4)) s.sp) := by
  cases site <;>
    simp (config := {decide := true}) [arguments, Site.arguments, baseRegister, byteOffset, quiet,
      decodedEvents, instructionObservation, dataAccesses, addImm, execInstWithSvc,
      execAddSubImm, evalAddSub, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
      State.advancePC, BitVec.add_assoc, List.range_succ]

theorem prefix_public {base : Address} {s t : State} (site : Site)
    (sp : s.sp = t.sp) (a : s.pc = base + BitVec.ofNat 64 (setupOffset site))
    (b : t.pc = base + BitVec.ofNat 64 (setupOffset site)) :
    prefixTrace site s = prefixTrace site t := by
  have stack (q : State) : (runDecoded (arguments site) q).sp = q.sp := by
    have same : (entered site q).sp = (runDecoded (arguments site) q).sp := by
      rw [entered, call, Crypto.Poly1305.ARM64.call_state]
      rfl
    exact same.symm.trans (arguments_effect site q).stack
  have calls := call_observation_public (s := runDecoded (arguments site) s)
    (t := runDecoded (arguments site) t) (BitVec.ofInt 64 (site.operation.armDelta - site.armOffset))
    ((argument_pc site a).trans (argument_pc site b).symm)
    ((stack s).trans (sp.trans (stack t).symm))
  unfold prefixTrace call
  rw [args_events, args_events, a.trans b.symm, sp, calls]

end Crypto.BlsFp2Inverse.ARM64
