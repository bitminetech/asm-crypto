import Proofs.KzgQuotientInDomain.ARMSeed

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Crypto.Kzg.QuotientInDomain.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.ChaCha20.ARM64 (execute)

variable {c d : Context} {s t u v : State}

theorem Public.domain_eq (same : Public c d) : c.domain = d.domain := by
  rw [Context.domain,Context.domain,same.base]

theorem Public.resume_eq (same : Public c d) : c.resumePC = d.resumePC := by
  rw [Context.resumePC,Context.resumePC,same.base]

theorem jump_public (same : Public c d) (a : Initialized c.entry s) (b : Initialized d.entry t) :
    jumpEvents c s = jumpEvents d t := by
  have pc : s.pc = t.pc := by
    have eq : c.entry.pc = d.entry.pc := same.base
    rw [a.pc,b.pc,eq]

  have sp : s.sp = t.sp := a.registers.stack.trans ((congrArg Stack.low same.stack).trans b.registers.stack.symm)

  simp only [jumpEvents,instructionObservation,dataAccesses,callAt,Arm64.execInstWithSvc,State.setPC,
    State.writeReg64,pc,sp]

theorem prelude_public (same : Public c d) (h : Ready c c.entry) (g : Ready d d.entry)
    (ls : Live c.entry) (lt : Live d.entry) :
    preludeTrace c = preludeTrace d ∧ (preludeTrace c).length ≤ 25 := by
  obtain ⟨eq,count⟩ := entry_public same h g ls lt
  unfold preludeTrace
  refine ⟨by rw [eq,jump_public same (h.reserve ls).2.1 (g.reserve lt).2.1],?_⟩
  rw [List.length_append]
  exact Nat.add_le_add count (show (jumpEvents c (reserved c.entry)).length ≤ 1 from Nat.le_refl _)

theorem seed_public (same : Public c d) (a : ReturnedDomain c s) (b : ReturnedDomain d t) :
    seedEvents s = seedEvents t ∧ (seedEvents s).length = 1 := by
  have pc : s.pc = t.pc := a.pc.trans (same.resume_eq.trans b.pc.symm)

  have sp : s.sp = t.sp := a.regs.stack.trans ((congrArg Stack.low same.stack).trans b.regs.stack.symm)
  unfold seedEvents
  rw [start_bytes]
  refine ⟨?_,rfl⟩

  simp [startOps,decodedEvents,instructionObservation,dataAccesses,Arm64.execInstWithSvc,
    Arm64.execMoveWide,State.writeReg,State.writeReg64,State.advancePC,State.setPC,pc,sp]

end Crypto.Kzg.QuotientInDomain.ARM64
