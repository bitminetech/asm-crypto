import Proofs.BlsFinalExponentiation.X86Serial
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.BlsFinalExponentiation.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.BlsFp12Mul (element values fp6_bytes_agree coefficientAt coefficient_valid coefficient_inside)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.X86_64 (Environment Event byteView ReportedAccess platformState savedReg)
open Crypto.HMACSHA256 (BorrowedNative)


open Crypto.BlsFp12CyclotomicPow.X86_64 (byteView_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem imageBorrow {base : Val} (c : Invocation base) : ImageBorrow c.cpu (parameters c.cpu c.size) :=
  ⟨fun i j h => .inl (.inl ⟨i,caller_region_contains_offset _ (c.code i) j h⟩)⟩

structure Result {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  outcome : Outcome (buffers c.cpu c.size) (byteView c.cpu.mem) (byteView s.mem) (s.regs.get .rax)
  returns : s.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  live : s.ms = none
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, s.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState s = platformState c.cpu
  frame : ∀ p, (parameters c.cpu c.size).protected p → ¬(parameters c.cpu c.size).exclusive p →
    s.mem.read p = c.cpu.mem.read p

private theorem transport {base : Val} (c : Invocation base) {out : Cpu} {m : Mem}
    (native : NativeResult c out) (agree : KeepsBorrowed (parameters c.cpu c.size) out.mem.read m.read) :
    Result c {out with mem := m} := by
  refine ⟨⟨native.outcome.1,?_,?_⟩,native.returns,native.live,native.stack,native.saved,native.platform,
    fun p held outside => (agree p held).trans (native.frame p outside)⟩
  · intro fit
    exact (values_agree c.valid.destination (fun p hit => byteView_cells
      (agree p (.inr (.inr (.inl hit)))))).trans (native.outcome.2.1 fit)
  · intro short p hit
    exact (byteView_cells (agree p (.inr (.inr hit)))).trans (native.outcome.2.2 short p hit)

theorem schedule {base : Val} (c : Invocation base) (env : Environment (parameters c.cpu c.size))
    {out : Cpu} {events : List Event} (path : Path c.cpu c.authority c.cpu events out)
    (result : NativeResult c out) :
    ∃ final, ScheduledPath c.cpu c.authority env 0 c.cpu events final ∧ Result c final ∧
      ∀ e ∈ events, CallAccess (parameters c.cpu c.size) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨mem, executed, agree⟩ :=
    path.scheduled env c.permissions (imageBorrow c) 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at executed
  exact ⟨_, executed, transport c result agree, path.rights c.permissions⟩

end Crypto.BlsFinalExponentiation.X86_64
