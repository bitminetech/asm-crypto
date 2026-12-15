import Proofs.BlsFinalExponentiation.RISCVClip
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg BorrowAgreement MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp12Mul (element values fp6_bytes_agree coefficientAt coefficient_valid coefficient_inside)
open Crypto.BlsFp6Neg (readFp6 readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read64)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation)

variable {base : Addr}

structure Call.Environment (c : Call base) where
  schedule : MemorySchedule c.scope.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess c.scope (event tick state)
  machine : Crypto.RISCV64.SailPort.Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : Placement c.cpu c.scope

def Execution (c : Call base) (env : c.Environment) (events : List (List Observation)) (out : CPU) : Prop :=
  (∃ final, SailPath env.schedule 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
  ∃ serial, FullPath c.cpu c.cpu events serial ∧
    ∀ p, ¬c.scope.exclusive p → serial.mem.cells p = c.cpu.mem.cells p

structure Result (c : Call base) (t : CPU) : Prop where
  outcome : Outcome (buffers c.cpu c.size) c.cpu.mem t.mem (t.reg 10#5)
  pc : t.pc = c.cpu.reg 1#5
  sp : t.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : Platform c.cpu t
  frame : ∀ p, c.scope.protected p → ¬c.scope.exclusive p → t.mem.cells p = c.cpu.mem.cells p

theorem transport (c : Call base) {raw out : CPU}
    (h : NativeResult (clipped c) (view c.scope raw)) (agree : BorrowAgreement c.scope.protected raw out)
    (frame : ∀ p, ¬c.scope.exclusive p → raw.mem.cells p = c.cpu.mem.cells p) : Result c out := by
  have regs (r : Reg) : out.reg r = raw.reg r := by simp only [CPU.reg, agree.registers]
  refine ⟨?_,agree.pc.symm.trans h.pc,(regs _).trans h.sp,fun i => (regs _).trans (h.saved i),
    fun r hr => (regs r).trans (h.platform r hr),
    fun p hit away => (agree.memory p hit).symm.trans (frame p away)⟩
  obtain ⟨statusEq,ok,small⟩ := h.result
  refine ⟨(regs _).trans statusEq,?_,?_⟩
  · intro fit
    have v := ok fit
    let p := (buffers c.cpu c.size).dst
    have valid := c.entry.valid.destination
    have words (i : Fin 2) : readFp6 out.mem (coefficientAt p i) = readFp6 raw.mem (coefficientAt p i) :=
      fp6_bytes_agree _ _ (coefficient_valid valid i)
        (fun a hit => (agree.memory a (.inr (.inr (.inl (coefficient_inside valid i a hit))))).symm)
    have low : readFp6 out.mem p = readFp6 raw.mem p := by simpa [coefficientAt] using words 0
    have high : readFp6 out.mem (p + 288#64) = readFp6 raw.mem (p + 288#64) := words 1
    have same : values out.mem p = values raw.mem p := by unfold values; rw [low,high]
    apply same.trans
    change values (view c.scope raw).mem p =
      reference (element (view c.scope c.cpu).mem (buffers c.cpu c.size).src) at v
    simpa only [values,element,readFp6,readFp2,readWords,view_mem,restricted_read64] using v
  · intro short p hit
    have own : c.scope.exclusive p := .inr hit
    have eq := small short p hit
    change (view c.scope raw).mem.cells p = (view c.scope c.cpu).mem.cells p at eq
    rw [view_mem,view_mem,restrict_exclusive _ own,restrict_exclusive _ own] at eq
    exact (agree.memory p (.inr own)).symm.trans eq

theorem realize (c : Call base) (env : c.Environment) {small : CPU} {events : List (List Observation)}
    (path : Path c.cpu c.scope (clipped c).cpu events small) (result : NativeResult (clipped c) small) :
    ∃ out, Execution c env events out ∧ Result c out ∧
      ∀ e ∈ events, ∀ access ∈ e.map Observation.event, CallAccess c.scope access := by
  obtain ⟨raw,final,out,serial,seen,frame,sail,state,keep,agree⟩ :=
    path.restore env.placement (clipped c).permissions env.schedule 0 (full := c.cpu) rfl
      (BorrowAgreement.refl _ _) env.board env.initial
  refine ⟨out,⟨⟨final,sail,state,keep⟩,raw,serial,frame⟩,transport c (seen ▸ result) agree frame,?_⟩
  intro e he access ha
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp ha
  exact path.rights (clipped c).permissions e he o ho

structure Public (c d : Call base) : Prop where
  stack : c.cpu.reg 2#5 = d.cpu.reg 2#5
  link : c.cpu.reg 1#5 = d.cpu.reg 1#5
  src : c.cpu.reg 10#5 = d.cpu.reg 10#5
  work : c.cpu.reg 11#5 = d.cpu.reg 11#5
  result : c.cpu.reg 12#5 = d.cpu.reg 12#5
  size : c.size = d.size

def specification : BorrowedNative where
  State := CPU
  Event := List Observation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun c => c.scope
  accesses e := e.map Observation.event
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => stepBound
  scheduled := fun c env events out => Execution c env events out
  costed := fun c env _ events out cost => Execution c env events out ∧ cost = events.length
  samePublic := fun a b => Public a b

namespace bls_final_exponentiation

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨s,_,e,count,path,_,result,_⟩ := paired (clipped c) (clipped c) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨out,sched,h,rights⟩ := realize c env path result
    exact ⟨out,e,sched,count,h,rights⟩
  · intro base c d envA envB same _
    change Public c d at same
    obtain ⟨s,t,e,_,a,b,h,k⟩ := paired (clipped c) (clipped d)
      ⟨same.stack,same.link,same.src,same.work,same.result,same.size⟩
    obtain ⟨u,x,_,_⟩ := realize c envA a h
    obtain ⟨v,y,_,_⟩ := realize d envB b k
    exact ⟨u,v,e,e.length,⟨x,rfl⟩,⟨y,rfl⟩⟩

#print axioms equal

end bls_final_exponentiation
end Crypto.BlsFinalExponentiation.RISCV64
