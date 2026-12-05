import Proofs.KzgFrPow.RISCVFinish
import Reference.KzgFrPow
import Proofs.KzgFrInverse.RISCVRegisterFrame
import Proofs.HMACSHA256.RISCV64SailCall

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.Kzg.FrInverse.RISCV64
open Crypto.Kzg.FrInverse (decode encode)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.HMACSHA256.RISCV64 (frameSlot within_scope)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrSub (ScalarBytes)
open EthLib.Base.ByteOrder (toLE ofLE_toLE)

structure Invocation.Environment {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (scope base call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base call.cpu) (event tick state)

def inputBytes (s : CPU) : ScalarBytes :=
  toLE 32 (readLimbs s.mem (sourceArea s).base).value

def exponentBytes (s : CPU) : ScalarBytes := toLE 32 (exponentAt s).value

def outputBytes (entry out : CPU) : ScalarBytes :=
  toLE 32 (readLimbs out.mem (resultArea entry).base).value

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  globalPointer : out.reg 3#5 = c.cpu.reg 3#5
  threadPointer : out.reg 4#5 = c.cpu.reg 4#5
  output : outputBytes c.cpu out = referenceBytes (inputBytes c.cpu) (exponentBytes c.cpu)
  frame : ∀ p, (scope base c.cpu).protected p → ¬(totalStack c.cpu).Contains p → ¬(resultArea c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem transport_result {base : Addr} (c : Invocation base) {s out : CPU}
    (serialFacts : SerialResult c s)
    (agreement : BorrowAgreement (scope base c.cpu).protected s out)
    (global : s.reg 3#5 = c.cpu.reg 3#5)
    (thread : s.reg 4#5 = c.cpu.reg 4#5) : Result c out := by
  have regs (r : Crypto.RISCV64.Reg) : out.reg r = s.reg r := by
    unfold CPU.reg
    rw [agreement.registers]
  have original : decode (inputBytes c.cpu) = originalFr c.cpu := by
    rw [decode, inputBytes, ofLE_toLE]
    have fits : (readLimbs c.cpu.mem (sourceArea c.cpu).base).value < 256 ^ 32 :=
      (readLimbs c.cpu.mem (sourceArea c.cpu).base).value_lt
    rw [Nat.mod_eq_of_lt fits]
    rfl
  have bytes : readLimbs out.mem (resultArea c.cpu).base = readLimbs s.mem (resultArea c.cpu).base :=
    block_read_same (resultArea c.cpu) c.resultExtent (by change 32 ≤ 32; decide)
      (fun p h => (agreement.memory p (.inr (.inr h))).symm)
  refine ⟨agreement.pc.symm.trans serialFacts.pc, (regs _).trans serialFacts.stack,
    fun i => (regs _).trans (serialFacts.saved i), (regs _).trans global, (regs _).trans thread, ?_,
    fun p held outside buffer => (agreement.memory p held).symm.trans (serialFacts.frame p outside buffer)⟩
  have fits : (exponentAt c.cpu).value < 256 ^ 32 := limbs_fit (readLimbs c.cpu.mem (exponentInput c.cpu).base)
  rw [outputBytes, bytes, serialFacts.result, answer, referenceBytes, original, exponentValue, exponentBytes,
    ofLE_toLE, Nat.mod_eq_of_lt fits]
  rfl

def Events {base : Addr} (c : Invocation base) := serialEvents c.cpu

theorem Invocation.schedule {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out, LinkedSchedule base env.schedule 0 c.cpu (Events c) out ∧ Result c out ∧
      ∀ e ∈ Events c, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a) := by
  obtain ⟨path, facts⟩ := c.serial_result
  have ownership := path.borrowed_accesses c.permissions
  have code (r : Routine) (i : Nat) (fits : i < byteLength r.bytes) :
      (scope base c.cpu).protected (r.address base + BitVec.ofNat 64 i) :=
    c.code_held _ ⟨r, i, by omega, rfl⟩
  obtain ⟨out, executed, agreed⟩ := path.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun event hit a member => within_scope (ownership event hit a member)) code
  obtain ⟨gp, tp⟩ := path.keeps_global_registers c.code
  exact ⟨out, executed, transport_result c facts agreed gp tp, ownership⟩

theorem ownership_events {base : Addr} (c : Invocation base) {events : List (List Access)}
    (allowed : ∀ event ∈ events, ∀ a ∈ event, CallAccess (scope base c.cpu) (memoryEvent a)) :
    ∀ event ∈ events, ∀ access ∈ event.map memoryEvent, CallAccess (scope base c.cpu) access := by
  intro event hit access member
  obtain ⟨a, seen, rfl⟩ := List.mem_map.mp member
  exact allowed event hit a seen

end Crypto.Kzg.FrPow.RISCV64
