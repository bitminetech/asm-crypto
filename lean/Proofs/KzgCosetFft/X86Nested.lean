import Proofs.KzgShiftVals.X86Equal

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.ShiftVals.X86_64.Nested

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess savedReg byteView)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)

open Crypto.X86_64 (Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

variable {base : Val} {parent : BorrowScope}

def CanRead (c : Entry base) (outer : BorrowScope) :=
  ∀ p, (scope base c.cpu c.n).protected p → outer.protected p
def CanUse (c : Entry base) (outer : BorrowScope) :=
  ∀ p, (scope base c.cpu c.n).exclusive p → outer.exclusive p

structure Run (c : Entry base) (env : Environment parent) (tick : Nat) (xs : List Event) (out : Cpu) : Prop where
  path : LinkedSchedule base c.borrowed.authority env tick c.cpu xs out
  values : ∀ i < c.n, (readLimbs out.mem (scalarArea c.borrowed i).base).value = expectedResidue c.borrowed i
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ j : Fin 6, out.regs.get (savedReg j) = c.cpu.regs.get (savedReg j)
  status : out.regs.get .rax = 0#64
  live : out.ms = none
  platform : shiftPlatform out = shiftPlatform c.cpu
  kept : ∀ p, parent.protected p → ¬(scope base c.cpu c.n).exclusive p → out.mem.read p = c.cpu.mem.read p
  access : ∀ e ∈ xs, CallAccess parent (ReportedAccess e.1 e.2.1 e.2.2)

theorem run (c : Entry base) (env : Environment parent) (tick : Nat)
    (protect : CanRead c parent) (use : CanUse c parent) {s : Cpu} {xs : List Event}
    (path : LinkedReplay base c.borrowed.authority c.cpu xs (returned s))
    (finished : LoopAt c.borrowed s c.n) (ret : Returned c.borrowed s (returned s)) :
    ∃ out, Run c env tick xs out := by
  have rights : ScopedAuthority parent c.borrowed.authority :=
    ⟨fun p h => protect p (c.borrowed.permissions.read p h),fun p h => use p (c.borrowed.permissions.write p h),
     fun p h => protect p (c.borrowed.permissions.exec p h)⟩
  obtain ⟨m, actual, held⟩ := path.scheduled env rights
    (fun r j h => protect _ (code_held c.borrowed r j h)) tick c.cpu.mem (KeepsBorrowed.refl _ _)
  have entry : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [entry] at actual
  refine ⟨{returned s with mem := m},actual,?_,ret.pc,ret.stack,ret.regs,ret.status,ret.live,
    path.keeps_platform,?_,path.borrowed_accesses rights⟩
  · intro i fit
    have values : readLimbs m (scalarArea c.borrowed i).base = readLimbs (returned s).mem (scalarArea c.borrowed i).base :=
      block_agrees _ (scalar_valid c.borrowed fit) (by decide : 32 ≤ 32) (fun p h =>
        same_cell_of_read (held p (protect p (Or.inr (Or.inr (scalar_inside c.borrowed fit p h))))))
    have output := congrArg (fun mem => (readLimbs mem (scalarArea c.borrowed i).base).value) ret.memory
    have proper : (readLimbs m (scalarArea c.borrowed i).base).value = expectedResidue c.borrowed i :=
      (congrArg Crypto.P256.ModAdd.Words.value values).trans (output.trans (finished.valuesDone i fit))
    exact proper
  · intro p hp off
    have full : MemoryFrame c.cpu.mem (returned s).mem (scope base c.cpu c.n).exclusive := by
      rw [ret.memory]
      exact finished.memory
    exact (held p hp).trans (Crypto.ARM64.Imported.read8_of_cell p (full p off))

end Crypto.Kzg.ShiftVals.X86_64.Nested
