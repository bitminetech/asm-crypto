import Proofs.KzgBlobToPoly.RISCVLoopTrace
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.Kzg.FrFromBytes.RISCV64 (encode)
open Crypto.Kzg.FrFromDigest.RISCV64 (savedReg)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  status : out.reg 10#5 = BlobToPoly.status (inputs c)
  written : ∀ i < (outputs c).length, some (encode (readLimbs out.mem (outputAt c i).base)) = (outputs c)[i]?
  untouched : ∀ i, (outputs c).length ≤ i → i < c.n → ∀ p, (outputAt c i).Contains p →
    out.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, (scope base c.cpu c.n).protected p → ¬(scope base c.cpu c.n).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p
  returned : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (savedReg i) = c.cpu.reg (savedReg i)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = c.cpu.reg r

theorem transport_result {base : Addr} {c : Invocation base} {s out : CPU} {events : List (List Access)}
    (ran : SerialResult c s events) (same : BorrowAgreement (scope base c.cpu c.n).protected s out) :
    Result c out := by
  have reg (r : Reg) : out.reg r = s.reg r := by simp only [CPU.reg, same.registers]
  refine ⟨(reg _).trans ran.status, ?_, ?_, ?_, same.pc.symm.trans ran.returned,
    (reg _).trans ran.stack, fun i => (reg _).trans (ran.saved i), fun r hit => (reg r).trans (ran.fixed r hit)⟩
  · intro i within
    have hi := Nat.lt_of_lt_of_le within (outputs_bounded c)
    have unchanged : readLimbs s.mem (outputAt c i).base = readLimbs out.mem (outputAt c i).base :=
      read_limbs_same (value_valid c.outputValid hi) (by change 32 ≤ 32; decide)
        (fun p held => same.memory p (.inr (.inr (value_inside c.outputValid hi p held))))
    rw [← unchanged]
    exact ran.output.filled i within
  · intro i hi count p held
    exact (same.memory p (.inr (.inr (value_inside c.outputValid count p held)))).symm.trans
      (ran.output.untouchedOutput i hi count p held)
  · intro p held away
    exact (same.memory p held).symm.trans (ran.output.frame p (fun hit => away (.inl hit)) (fun hit => away (.inr hit)))

theorem scheduled {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out events, SailExecution c env events out ∧ events.length ≤ 2048 * c.n + 36 ∧ Result c out.1 ∧
      ∀ e ∈ events, ∀ access ∈ e, CallAccess (scope base c.cpu c.n) (memoryEvent access) := by
  obtain ⟨s, events, ran⟩ := serial c
  obtain ⟨machine, out, run, agrees, system, same, allowed⟩ := realize_path c env ran.path
  exact ⟨(out, machine), events, ⟨run, agrees, system⟩, ran.bounded, transport_result ran same, allowed⟩

def specification : BorrowedNative where
  State := EndState
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu c.n
  accesses := List.map memoryEvent
  environmentAccess env tick s := env.event tick s.1
  permittedEnvironment env tick s := env.permitted tick s.1
  result := fun c out => Result c out.1
  stepBound := fun c => 2048 * c.n + 36
  scheduled := SailExecution
  costed := fun c env profile seen out cost => SailExecution c env seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace kzg_blob_to_poly

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, ran, bound, result, allowed⟩ := scheduled c env
    refine ⟨out, events, ran, bound, result, ?_⟩
    intro e seen access member
    obtain ⟨actual, real, rfl⟩ := List.mem_map.mp member
    exact allowed e seen actual real
  · intro base c d envA envB same profile
    obtain ⟨outA, outB, events, runA, runB⟩ := paired same envA envB
    exact ⟨outA, outB, events, (events.map profile).sum, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

end kzg_blob_to_poly

end Crypto.Kzg.BlobToPoly.RISCV64
