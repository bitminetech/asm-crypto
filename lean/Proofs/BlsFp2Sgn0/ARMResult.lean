import Proofs.BlsFp2Sgn0.ARMFinish
import Proofs.BlsFp2SignBit.ARMExterior
import Proofs.AES128CTR.ARM64Registers
import Proofs.KzgFrCanonical.ARMResult

namespace Crypto.BlsFp2Sgn0.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.BlsFp2SignBit.ARM64 (markCall mark_call keeps_outside)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

variable {base : Word} {c : Invocation base}

structure Result (c : Invocation base) (final : State) : Prop where
  value : final.mem.read64 (outputRegion c.cpu).base =
    reference (readWords c.cpu.mem (coefficient c.cpu false).base).bytes
      (readWords c.cpu.mem (coefficient c.cpu true).base).bytes
  statusCode : final.readReg64 .x0 = 0#64
  returns : final.pc = c.cpu.readReg64 .lr
  running : final.status = .Running
  abi : ModeledCPUABI c.cpu final
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → final.mem.cells p = c.cpu.mem.cells p

private def keepPlatform (r : Nat) : Bool := r == 18

private theorem branch_frame (s : State) (resume next : Word) : RegisterFrame keepPlatform s (markCall s resume next) := by
  have branch := mark_call s resume next
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r used
  have exactReg : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp used)
  subst r
  exact branch.reg _ (by decide)

private theorem retain_platform {s t : State} (held : ModeledCPUABI s t) : RegisterFrame keepPlatform s t := by
  refine ⟨?_, held.vectors, held.fpsr, held.threadPointer⟩
  intro r used
  have exactReg : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp used)
  subst r
  exact congrFun held.nonvolatile 0

theorem result_abi {a b d e : List InstructionObservation} {mid last : State} (r : Route c a b d e mid last)
    (frame : Crypto.BlsFpCanonical.ARM64.FrameRestored c.cpu (emitted last) (finished last)) :
    ModeledCPUABI c.cpu (finished last) := by
  have entry := decoded_register_frame keepPlatform beforeFirst c.cpu (by decide +kernel)
  rw [c.enters] at entry
  have first : RegisterFrame keepPlatform c.cpu (calledFirst c) := entry.trans (branch_frame _ _ _)
  have lower := first.trans (retain_platform r.lowerResult.abi)
  have again := decoded_register_frame keepPlatform beforeSecond mid (by decide +kernel)
  change RegisterFrame keepPlatform mid (prepared mid) at again
  have second : RegisterFrame keepPlatform mid (calledSecond base mid) := again.trans (branch_frame _ _ _)
  have upper := (lower.trans second).trans (retain_platform r.upperResult.abi)
  have select : RegisterFrame keepPlatform last (emitted last) :=
    decoded_register_frame _ emit _ (by decide +kernel)
  have exit : RegisterFrame keepPlatform (emitted last) (finished last) :=
    decoded_register_frame _ epilogue _ (by decide +kernel)
  have preserved := (upper.trans select).trans exit
  refine ⟨?_, frame.stack, preserved.vectors, preserved.fpsr, preserved.threadPointer⟩
  funext i
  unfold nonvolatile
  by_cases first : i.val = 0
  · simpa only [first] using preserved.regs 18#5 (by decide)
  · obtain ⟨slot, slotKnown⟩ := Crypto.Kzg.FrCanonical.ARM64.other_saved i first
    rw [← slotKnown]
    exact frame.saves slot

private theorem read_result (m : Arm64.Memory) (p w : Word) : (m.write64 p w).read64 p = w := by
  have out := writeWords_word m p (fun _ => w) 1 0 (by decide) (by decide)
  simpa only [Crypto.HMACSHA256.ARM64.writeWords, Nat.mul_zero, BitVec.add_zero] using out

theorem Route.result {a b d e : List InstructionObservation} {mid last : State} (r : Route c a b d e mid last)
    (returned : Crypto.BlsFpCanonical.ARM64.FrameRestored c.cpu (emitted last) (finished last))
    {events : List InstructionObservation} (native : LinkedExecution (imageAt base) c.cpu events (finished last)) :
    Result c (finished last) := by
  have effect := r.emit
  have unchangedEmit := decoded_register_frame (fun r => r == 0) Crypto.BlsFp2Sgn0.ARM64.emit last (by decide +kernel)
  have unchangedExit := decoded_register_frame (fun r => r == 0) epilogue (emitted last) (by decide +kernel)
  have status := (unchangedExit.regs 0#5 (by decide)).trans ((unchangedEmit.regs 0#5 (by decide)).trans r.upperResult.statusCode)
  refine ⟨?_, status, returned.link, returned.status.trans (effect.status.trans r.upperResult.live),
    result_abi r returned, ?_⟩
  · rw [returned.memory, effect.result, r.target, r.value]
    exact read_result _ _ _
  · intro p _ outside
    exact keeps_outside native p (fun e present write => outside ((native.borrowed_accesses c.permissions e present).2.1 p write))

end Crypto.BlsFp2Sgn0.ARM64
