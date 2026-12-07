import Proofs.BlsFp2Sqrt.RISCVFinish
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  memory : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  state : StateAgrees machine c.cpu
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

def SailExecution {base : Addr} {c : Invocation base} (env : c.Environment) (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, SailPath env.memory base 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

private theorem output_agreement {base : Addr} (c : Invocation base) {s t : CPU}
    (same : BorrowAgreement (scope base c.cpu).protected s t) :
    resultValues s.mem (outputArea c.cpu).base = resultValues t.mem (outputArea c.cpu).base := by
  have chunk (i : Fin 2) :
      readWords s.mem ((outputArea c.cpu).base + BitVec.ofNat 64 (48 * Fin.val i)) =
      readWords t.mem ((outputArea c.cpu).base + BitVec.ofNat 64 (48 * Fin.val i)) := by
    have range : 48 * Fin.val i + 48 ≤ 96 := by have := i.isLt; omega
    apply read_field_agree _ (regionSlice_valid _ (48 * Fin.val i) 48 c.output.extent range)
    exact fun p hit => same.memory p (.inr (.inr (regionSlice_inside _ (48 * Fin.val i) 48 c.output.extent range p hit)))
  have lo := chunk 0
  simp only [show BitVec.ofNat 64 (48 * (0 : Fin 2).val) = 0#64 from rfl, BitVec.add_zero] at lo
  have hi : readWords s.mem ((outputArea c.cpu).base+48#64) = readWords t.mem ((outputArea c.cpu).base+48#64) := chunk 1
  unfold resultValues readFp2
  rw [lo, hi]

theorem realize {base : Addr} (c : Invocation base) (env : c.Environment) {serial : CPU} {events : List (List Access)}
    (path : Native c c.cpu events serial) (facts : CallResult c serial) :
    ∃ actual, SailExecution env events actual ∧ CallResult c actual ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (scope base c.cpu) a := by
  obtain ⟨final, actual, scheduled, state, system, agreed⟩ := path.scheduled
    env.memory env.ram 0 env.board env.state (BorrowAgreement.refl _ _)
  have same (r : Reg) : actual.reg r = serial.reg r := by simp only [CPU.reg, agreed.registers]
  have output := output_agreement c agreed
  refine ⟨actual, ⟨final,scheduled,state,system⟩, ⟨(same _).trans facts.status,
    fun v h => output.symm.trans (facts.value v h),
    fun fail p held => (agreed.memory p (.inr (.inr held))).symm.trans (facts.failure fail p held),
    fun p held stack out => (agreed.memory p held).symm.trans (facts.frame p held stack out),
    agreed.pc.symm.trans facts.pc, (same _).trans facts.stack, fun i => (same _).trans (facts.saved i),
    fun r h => (same r).trans (facts.platform r h)⟩, ?_⟩
  intro e present a accessed
  obtain ⟨original, included, rfl⟩ := List.mem_map.mp accessed
  exact path.borrowed e present original included

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := CallResult
  stepBound := fun _ => instructionBound
  scheduled := fun _ env events out => SailExecution env events out
  costed := fun _ env _ events out cost => SailExecution env events out ∧ cost = events.length
  samePublic := SamePublic

namespace bls_fp2_sqrt

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨_,_,trace,limit,path,_,facts,_⟩ := whole_pair (SamePublic.refl c)
    obtain ⟨out,scheduled,value,permitted⟩ := realize c env path facts
    exact ⟨out,trace,scheduled,limit,value,permitted⟩
  · intro base c d envC envD shared _
    obtain ⟨_,_,trace,_,pathC,pathD,factsC,factsD⟩ := whole_pair shared
    obtain ⟨outC,runC,_,_⟩ := realize c envC pathC factsC
    obtain ⟨outD,runD,_,_⟩ := realize d envD pathD factsD
    exact ⟨outC,outD,trace,trace.length,⟨runC,rfl⟩,⟨runD,rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_fp2_sqrt
end Crypto.BlsFp2Sqrt.RISCV64
