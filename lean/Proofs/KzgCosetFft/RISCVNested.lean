import Proofs.KzgShiftVals.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.ShiftVals.RISCV64.Nested

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.Kzg.ShiftVals.RISCV64.Frame (savedReg)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.ShiftVals.ARM64 (read_unchanged)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_regs restricted_read64)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE toLE)
open Crypto.Kzg.FrSub (modulus)

open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

variable {base : Addr} {parent : BorrowScope}

def CanRead (c : Invocation base) (outer : BorrowScope) :=
  ∀ p, (scope base c.cpu c.n).protected p → outer.protected p
def CanUse (c : Invocation base) (outer : BorrowScope) :=
  ∀ p, (scope base c.cpu c.n).exclusive p → outer.exclusive p

structure Run (c : Invocation base) (env : MemorySchedule parent.protected) (tick : Nat) (m : Machine)
    (es : List (List Access)) (n : Machine) (out : CPU) : Prop where
  path : NativeExecution env tick m c.cpu es n out
  state : StateAgrees n out
  system : SystemRegistersAgree m n
  values : ∀ i < c.n, (readLimbs out.mem (scalarArea c i).base).value = expectedResidue c i
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  zero : out.reg 10#5 = 0#64
  saved : ∀ j : Fin 13, out.reg (savedReg j) = c.cpu.reg (savedReg j)
  fixed : ∀ r ∈ fixedRegisters, out.reg r = c.cpu.reg r
  kept : ∀ p, parent.protected p → ¬(scope base c.cpu c.n).exclusive p → out.mem.cells p = c.cpu.mem.cells p
  access : ∀ e ∈ es, ∀ a ∈ e, CallAccess parent (memoryEvent a)

theorem run (c : Invocation base) (env : MemorySchedule parent.protected) (tick : Nat) (m : Machine)
    (protect : CanRead c parent) (use : CanUse c parent)
    (ram : ∀ p, parent.protected p → RAMWindow p 1) (board : ScalarBoard m) (initial : StateAgrees m c.cpu)
    (code : ∀ i : Image, ScheduledCode env i.bytes (i.address base) c.cpu)
    {s : CPU} {trace : List (List Access)} (path : Path base c.borrowed.cpu trace (returned s))
    (fin : LoopAt c.borrowed s c.n) (ret : Returned c.borrowed s (returned s)) :
    ∃ last actual, Run c env tick m trace last actual := by
  obtain ⟨modeled, full, small, frame⟩ := path.restore (scope base c.cpu c.n) c.cpu rfl
  have grants := path.allowed c.borrowed_permissions
  have safe : ∀ e ∈ trace, ∀ a ∈ e, CallAccess parent (memoryEvent a) := by
    intro e he a ha
    have g := grants e he a ha
    exact ⟨fun p h => protect p (g.1 p h),fun p h => use p (g.2.1 p h),g.2.2⟩
  obtain ⟨last,actual,run,agrees,system,agree⟩ := full.scheduled safe env ram tick m board c.cpu initial
    (BorrowAgreement.refl _ _) code
  have regs (r : Reg) : actual.reg r = (returned s).reg r := by
    simp only [small, Crypto.BlsFp6Mul.RISCV64.view_regs, CPU.reg, agree.registers]
  have pc : actual.pc = (returned s).pc := by rw [small, view_pc, agree.pc]
  refine ⟨last,actual,run,agrees,system,?_,pc.trans ret.pc,(regs _).trans ret.stack,
    (regs _).trans ret.zero, fun j => (regs _).trans (ret.savedRegs j),
    fun r h => (regs r).trans ((congrArg (fun cpu => cpu.reg r) small).trans (full.fixed c.images c.code_rights r h)),
    fun p hp off => (agree.memory p hp).symm.trans (frame p off),safe⟩
  intro i fit
  have after : readLimbs actual.mem (scalarArea c i).base = readLimbs (returned s).mem (scalarArea c i).base :=
    calc
      _ = readLimbs modeled.mem (scalarArea c i).base :=
        read_unchanged (scalar_valid c fit) (by decide : 32 ≤ 32)
          (fun p h => (agree.memory p (protect p (Or.inr (Or.inr (scalar_inside c fit p h))))).symm)
      _ = _ := by simp only [small, view_mem, readLimbs, restricted_read64]
  have exactValue : (readLimbs s.mem (scalarArea c i).base).value = expectedResidue c i :=
    (fin.valuesDone i fit).trans (expected_borrowed c i)
  rw [after, ret.memory, exactValue]

end Crypto.Kzg.ShiftVals.RISCV64.Nested
