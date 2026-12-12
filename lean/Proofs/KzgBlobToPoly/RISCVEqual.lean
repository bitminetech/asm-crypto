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
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem)
open Parser (read_limbs_view cells_view_exclusive)
open Crypto.RISCV64.SailPort (readGpr SystemRegistersAgree)

theorem sail_fixed_registers {base : Addr} {c : Invocation base} {env : c.Environment}
    {events : List (List Access)} {out : EndState} (run : SailExecution c env events out)
    (fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.1.reg r = c.cpu.reg r) :
    (∀ r ∈ ([3#5, 4#5] : List Reg), readGpr out.2 r = readGpr env.machine r) ∧
      SystemRegistersAgree env.machine out.2 := by
  refine ⟨?_, run.2.2⟩
  intro r member
  rw [run.2.1.regs.gprs, env.initial.regs.gprs, fixed r member]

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

theorem scheduled {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out events, SailExecution c env events out ∧ events.length ≤ 2048 * c.n + 36 ∧ Result c out.1 ∧
      ∀ e ∈ events, ∀ access ∈ e, CallAccess (scope base c.cpu c.n) (memoryEvent access) := by
  obtain ⟨s, events, ran⟩ := serial c.borrowed
  obtain ⟨physical, machine, out, run, agrees, system, same, exactView, frame, allowed⟩ :=
    realize_path c env ran.path
  have reg (r : Reg) : out.reg r = s.reg r := by
    rw [exactView]
    simp only [view, CPU.write, CPU.reg, same.registers]
  have outcome := borrowed_inputs c
  have prefixEq : outputs c.borrowed = outputs c := congrArg writtenPrefix outcome
  have result : Result c out := by
    refine ⟨(reg _).trans (ran.status.trans (congrArg BlobToPoly.status outcome)), ?_, ?_, ?_,
      same.pc.symm.trans ((congrArg CPU.pc exactView).symm.trans ran.returned),
      (reg _).trans ran.stack, fun i => (reg _).trans (ran.saved i), fun r hit => (reg r).trans (ran.fixed r hit)⟩
    · intro i within
      have hi := Nat.lt_of_lt_of_le within (outputs_bounded c)
      have unchanged : readLimbs physical.mem (outputAt c i).base = readLimbs out.mem (outputAt c i).base :=
        read_limbs_same (value_valid c.outputValid hi) (by change 32 ≤ 32; decide)
          (fun p held => same.memory p (.inr (.inr (value_inside c.outputValid hi p held))))
      rw [← unchanged, ← read_limbs_view (scope base c.cpu c.n),
        ← show s.mem = restrictMem _ physical.mem from congrArg CPU.mem exactView]
      rw [← prefixEq] at within ⊢
      exact ran.output.filled i within
    · intro i hi count p held
      have selected : (scope base c.cpu c.n).exclusive p := .inr (value_inside c.outputValid count p held)
      rw [← prefixEq] at hi
      have kept := ran.output.untouchedOutput i hi count p held
      rw [exactView] at kept
      change (restrictMem _ physical.mem).cells p = (restrictMem _ c.cpu.mem).cells p at kept
      simp only [cells_view_exclusive _ _ _ selected] at kept
      exact (same.memory p (.inr selected)).symm.trans kept
    · intro p held outside
      exact (same.memory p held).symm.trans (frame p outside)
  exact ⟨(out, machine), events, ⟨run, agrees, system⟩, ran.bounded, result, allowed⟩

def PinnedNativeResult {base : Addr} (c : Invocation base) (out : EndState) : Prop :=
  Result c out.1 ∧ PinnedResult (inputVector (n := c.n) c.cpu.mem (c.cpu.reg 10#5)) (fun i => (readLimbs out.1.mem (outputAt c i).base).value)

theorem result_refines_pinned {base : Addr} {c : Invocation base} {out : EndState}
    (result : Result c out.1) : PinnedNativeResult c out :=
  ⟨result, pinned_result _ _ (fun i => (show Crypto.P256.ModAdd.Words from readLimbs out.1.mem (outputAt c i).base).value_lt)
    result.written⟩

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
  result := PinnedNativeResult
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
    refine ⟨out, events, ran, bound, result_refines_pinned result, ?_⟩
    intro e seen access member
    obtain ⟨actual, real, rfl⟩ := List.mem_map.mp member
    exact allowed e seen actual real
  · intro base c d envA envB same profile
    obtain ⟨outA, outB, events, runA, runB⟩ := paired same envA envB
    exact ⟨outA, outB, events, (events.map profile).sum, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

end kzg_blob_to_poly

end Crypto.Kzg.BlobToPoly.RISCV64
