import Proofs.BlsFp12CyclotomicPow.X86Paired
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.BlsFp12Mul (element values fp6_bytes_agree coefficientAt coefficient_valid coefficient_inside)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.X86_64 (Environment Event byteView ReportedAccess platformState savedReg)
open Crypto.HMACSHA256 (BorrowedNative)

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : values (byteView out.mem) (resultRegion c.cpu).base =
    reference (element (byteView c.cpu.mem) (baseRegion c.cpu).base) (exponent c.cpu)
  status : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (link c.cpu).base
  live : out.ms = none
  stackPointer : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (parameters c.cpu).protected p → ¬(stack c.cpu).Contains p → ¬(resultRegion c.cpu).Contains p →
    out.mem.read p = c.cpu.mem.read p

private theorem transport {base : Val} (c : Invocation base) {out : Cpu} {m : Mem}
    (native : NativeResult c out) (agree : KeepsBorrowed (parameters c.cpu) out.mem.read m.read) :
    Result c {out with mem := m} := by
  have same (i : Fin 2) :
      readFp6 (byteView m) (coefficientAt (resultRegion c.cpu).base i) =
        readFp6 (byteView out.mem) (coefficientAt (resultRegion c.cpu).base i) := by
    apply fp6_bytes_agree _ _ (coefficient_valid c.resultValid i)
    intro p inside
    exact congrArg (fun b => some (none, b)) (agree p (.inr (.inl (coefficient_inside c.resultValid i p inside))))
  refine ⟨?_, native.status, native.returns, native.live, native.stackPointer, native.saved, native.platform,
    fun p held noStack noResult => (agree p held).trans (native.frame p noStack noResult)⟩
  change values (byteView m) (resultRegion c.cpu).base = _
  unfold values
  rw [show readFp6 (byteView m) (resultRegion c.cpu).base = _ from by simpa [coefficientAt] using same 0,
    show readFp6 (byteView m) ((resultRegion c.cpu).base + 288#64) = _ from by simpa [coefficientAt] using same 1]
  exact native.value

theorem schedule {base : Val} (c : Invocation base) (env : Environment (parameters c.cpu))
    {out : Cpu} {events : List Event} (path : Path c.cpu c.authority c.cpu events out)
    (result : NativeResult c out) :
    ∃ final, ScheduledPath c.cpu c.authority env 0 c.cpu events final ∧ Result c final ∧
      ∀ e ∈ events, CallAccess (parameters c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨mem, executed, agree⟩ :=
    path.scheduled env c.permissions (imageBorrow c) 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at executed
  exact ⟨_, executed, transport c result agree, path.rights c.permissions⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := fun c => Environment (parameters c.cpu)
  Profile := fun _ => Unit
  scope := fun {_base} c => parameters c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c => Result c
  stepBound := fun _ => traceBound
  scheduled := fun {_base} c env events out => ScheduledPath c.cpu c.authority env 0 c.cpu events out
  costed := fun {_base} c env _ events out cost =>
    ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

private theorem complete_execution : specification.Complete := by
  intro base c env
  obtain ⟨_, _, events, path, _, native, _, count⟩ := paired c c ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨out, executed, result, rights⟩ := schedule c env path native
  exact ⟨out, events, executed, count, result, fun e member x atEvent =>
    List.mem_singleton.mp atEvent ▸ rights e member⟩

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨_, _, events, pa, pb, ra, rb, _⟩ := paired a b same
  obtain ⟨outA, sa, _, _⟩ := schedule a envA pa ra
  obtain ⟨outB, sb, _, _⟩ := schedule b envB pb rb
  exact ⟨outA, outB, events, events.length, ⟨sa, rfl⟩, ⟨sb, rfl⟩⟩

namespace bls_fp12_cyclotomic_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete_execution timing (fun _ => ()) (fun h => h.1)

#print axioms equal

end bls_fp12_cyclotomic_pow
end Crypto.BlsFp12CyclotomicPow.X86_64
