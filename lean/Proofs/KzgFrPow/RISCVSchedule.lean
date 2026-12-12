import Proofs.KzgFrPow.RISCVFinish
import Reference.KzgFrPow
import Proofs.KzgFrPow.RISCVRegisterFrame
import Proofs.KzgFrPow.RISCVBorrowed
import Proofs.HMACSHA256.RISCV64SailCall

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.Kzg.FrInverse (decode encode)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.BlsFp6Mul.RISCV64 (view view_register view_pc view_mem restricted_read64 restricted_scope)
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
  status : out.reg 10#5 = 0
  saved : ∀ i : Fin 13, out.reg (saved[i.val]?.getD 0) = c.cpu.reg (saved[i.val]?.getD 0)
  globalPointer : out.reg 3#5 = c.cpu.reg 3#5
  threadPointer : out.reg 4#5 = c.cpu.reg 4#5
  output : outputBytes c.cpu out = referenceBytes (inputBytes c.cpu) (exponentBytes c.cpu)
  frame : ∀ p, (scope base c.cpu).protected p → ¬(totalStack c.cpu).Contains p → ¬(resultArea c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem transport_result {base : Addr} (c : Invocation base) {s out : CPU}
    (serialFacts : SerialResult c.borrowed (serial c.borrowed.cpu))
    (serialView : serial c.borrowed.cpu = view (scope base c.cpu) s)
    (agreement : BorrowAgreement (scope base c.cpu).protected s out)
    (outside : ∀ p, ¬(scope base c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p)
    (global : s.reg 3#5 = c.cpu.reg 3#5)
    (thread : s.reg 4#5 = c.cpu.reg 4#5) : Result c out := by
  have regs (r : Crypto.RISCV64.Reg) : out.reg r = s.reg r := by
    unfold CPU.reg
    rw [agreement.registers]
  have prereg (r : Crypto.RISCV64.Reg) : (serial c.borrowed.cpu).reg r = s.reg r :=
    congrArg (fun state => state.reg r) serialView
  have prepc : (serial c.borrowed.cpu).pc = s.pc := (congrArg CPU.pc serialView).trans rfl
  have original : decode (inputBytes c.cpu) = originalFr c.cpu := by
    rw [decode, inputBytes, ofLE_toLE]
    have fits : (readLimbs c.cpu.mem (sourceArea c.cpu).base).value < 256 ^ 32 :=
      (readLimbs c.cpu.mem (sourceArea c.cpu).base).value_lt
    rw [Nat.mod_eq_of_lt fits]
    rfl
  have bytes : readLimbs out.mem (resultArea c.cpu).base = readLimbs s.mem (resultArea c.cpu).base :=
    block_read_same (resultArea c.cpu) c.resultExtent (by change 32 ≤ 32; decide)
      (fun p h => (agreement.memory p (.inr (.inr h))).symm)
  have linked : readLimbs (serial c.borrowed.cpu).mem (resultArea c.borrowed.cpu).base =
      readLimbs s.mem (resultArea c.cpu).base := by
    rw [serialView]
    simp only [view_mem, readLimbs, restricted_read64]
    rfl
  have numerical : (readLimbs s.mem (resultArea c.cpu).base).value = answer c.cpu := by
    rw [← linked, serialFacts.result]
    simp only [answer, originalFr, exponentAt, Invocation.borrowed, view_mem, readLimbs, restricted_read64]
    rfl
  refine ⟨agreement.pc.symm.trans (prepc.symm.trans serialFacts.pc), (regs _).trans ((prereg _).symm.trans serialFacts.stack),
    (regs _).trans ((prereg _).symm.trans serialFacts.status),
    fun i => (regs _).trans ((prereg _).symm.trans (serialFacts.saved i)),
    (regs _).trans global, (regs _).trans thread, ?_,
    fun p held outsideStack outsideBuffer => (agreement.memory p held).symm.trans
      (outside p (fun h => h.elim outsideStack outsideBuffer))⟩
  have fits : (exponentAt c.cpu).value < 256 ^ 32 := limbs_fit (readLimbs c.cpu.mem (exponentInput c.cpu).base)
  rw [outputBytes, bytes, numerical, answer, referenceBytes, original, exponentValue, exponentBytes,
    ofLE_toLE, Nat.mod_eq_of_lt fits]
  rfl

noncomputable def Events {base : Addr} (c : Invocation base) := serialEvents c.borrowed.cpu

theorem Invocation.schedule {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out, LinkedSchedule base env.schedule 0 c.cpu (Events c) out ∧ Result c out ∧
      ∀ e ∈ Events c, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a) := by
  obtain ⟨small, facts⟩ := c.borrowed.serial_result
  have ownership := small.borrowed_accesses (restricted_scope (scope base c.cpu) c.cpu.mem)
  obtain ⟨endState, path, restricted, frame⟩ := small.restore (scope base c.cpu) c.cpu rfl
  have code (r : Routine) (i : Nat) (fits : i < byteLength r.bytes) :
      (scope base c.cpu).protected (r.address base + BitVec.ofNat 64 i) :=
    c.code_held r i (by omega)
  obtain ⟨out, executed, agreed⟩ := path.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun event hit a member => within_scope (ownership event hit a member)) code
  obtain ⟨gp, tp⟩ := path.keeps_global_registers c.code
  exact ⟨out, executed, transport_result c facts restricted agreed frame gp tp, ownership⟩

theorem ownership_events {base : Addr} (c : Invocation base) {events : List (List Access)}
    (allowed : ∀ event ∈ events, ∀ a ∈ event, CallAccess (scope base c.cpu) (memoryEvent a)) :
    ∀ event ∈ events, ∀ access ∈ event.map memoryEvent, CallAccess (scope base c.cpu) access := by
  intro event hit access member
  obtain ⟨a, seen, rfl⟩ := List.mem_map.mp member
  exact allowed event hit a seen

end Crypto.Kzg.FrPow.RISCV64
