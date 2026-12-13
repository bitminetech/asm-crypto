import Proofs.HMACSHA256.RISCV64KeyAccess

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure KeySailEnvironment (scope : BorrowScope) where
  schedule : MemorySchedule scope.protected
  effect : Nat → CPU → AccessEvent
  allowed : ∀ tick state, EnvironmentAccess scope (effect tick state)

structure KeySailResult (s out : CPU) (input : ByteList) (scope : BorrowScope) : Prop where
  returnPC : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  status : out.reg 10#5 = 0
  pointers : PreservesPointers s out
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  bytes : ∀ i : Fin 64, out.mem.read8 (s.reg 11#5 + BitVec.ofNat 64 i.val) = (hmacKey input)[i.val].toBitVec
  frame : ∀ p, scope.protected p → ¬ (keyWorkspace s).Contains p → ¬ (keyBlockRegion s).Contains p →
    out.mem.cells p = s.mem.cells p

theorem key_sail_scheduled {base : Addr} {s : CPU} {input : ByteList} {extent : Nat}
    (c : KeyCall base s input extent) (env : KeySailEnvironment (keySailBorrow base s extent)) (tick : Nat)
    (shaValid : (callerImage (shaAddress base)).Valid) :
    ∃ actual events, ScheduledExecution base env.schedule tick s events actual ∧
      KeyOwned base (keySailBorrow base s extent) events ∧ KeyTraceAt base s input extent events ∧
      events.length ≤ keyStepBound input.bytes.size ∧ KeySailResult s actual input (keySailBorrow base s extent) := by
  obtain ⟨serial, events, run, bound, pc, sp, status, saved, bytes, frame, shape, pointers⟩ := key_execution_from_caller_at
    base s input extent c.pc c.layout c.accessible c.sizeBound c.lengthBound c.encoded c.resources c.sha
    c.code.loaded c.code.aligned c.code.executable c.returnAligned
  have owned := key_trace_owned c shape
  obtain ⟨actual, schedule, agreement⟩ := run.scheduled env.schedule tick (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (owned e he a ha).1)
    (fun j hj => .inl (.inl (.inl (caller_region_contains_offset _ shaValid j
      (Nat.lt_of_lt_of_le hj (by change codeEnd ≤ image.size; decide +kernel))))))
  have reg (r : Reg) : actual.reg r = serial.reg r := by
    unfold CPU.reg
    rw [← agreement.registers]
  refine ⟨actual, events, schedule, owned, shape, bound, ⟨agreement.pc.symm.trans pc,
    (reg _).trans sp, (reg _).trans status, (fun r h => (reg r).trans (pointers r h)), (fun i => (reg _).trans (saved i)), ?_, ?_⟩⟩
  · intro i
    have cell := caller_region_contains_offset (keyBlockRegion s) c.resources.blockValid i.val i.isLt
    exact (read8_same _ (agreement.memory _ (.inr (.inr cell))).symm).trans (bytes i)
  · intro p own offStack offOutput
    exact (agreement.memory p own).symm.trans (frame p offStack offOutput)

end Crypto.HMACSHA256.RISCV64
