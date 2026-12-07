import Proofs.BlsPsi2.RISCVObservations
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsG2Affine.RISCV64 (SailPath)

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (scope base c.cpu) (event tick s)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

def SailExecution {base : Addr} {c : Invocation base} (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, SailPath env.schedule (affineInverseBase base c.cpu) 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : readState out.mem (pointArea c.cpu).base = reference (originalPoint c.cpu)
  status : out.reg 10 = 0#64
  returns : out.pc = c.cpu.reg 1
  stack : out.reg 2 = c.cpu.reg 2
  regs : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : out.reg 3 = c.cpu.reg 3 ∧ out.reg 4 = c.cpu.reg 4
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(pointArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem result_agreement {base : Addr} (c : Invocation base) {s t : CPU}
    (same : BorrowAgreement (scope base c.cpu).protected s t) :
    readState s.mem (pointArea c.cpu).base = readState t.mem (pointArea c.cpu).base := by
  have part (i : Fin 3) :
      readCoordinate s.mem (coordinateArea (pointArea c.cpu).base i).base =
      readCoordinate t.mem (coordinateArea (pointArea c.cpu).base i).base := by
    apply read_agrees _ rfl (coordinate_valid c.point.extent i)
    exact fun p held => same.memory p (.inr (.inl (coordinate_inside c.point.extent i p held)))
  exact congrArg₂ Prod.mk (part 0) (congrArg₂ Prod.mk (part 1) (part 2))

attribute [local irreducible] affineCPU finalCPU fullTrace in
set_option maxRecDepth 14000 in
theorem realize {base : Addr} (c : Invocation base) (env : c.Environment) {a u : CPU} {events}
    (path : AffineNative (affineCall c) (affineCPU c.cpu) events a)
    (r : AffineResult (affineCall c) a) (o : Outer c a u) :
    ∃ out, SailExecution env (fullTrace c.cpu a u events) out ∧ Result c out ∧
      ∀ event ∈ fullTrace c.cpu a u events, ∀ access ∈ event.map memoryEvent,
        CallAccess (scope base c.cpu) access := by
  obtain ⟨final,out,history,matched,system,agree⟩ :=
    retire_full path r o env.schedule 0 env.ram env.board env.initial (BorrowAgreement.refl _ _)
  have serial := outer_serial path r o
  have reg (r : Reg) : out.reg r = (finalCPU u).reg r := by simp only [CPU.reg,agree.registers]
  refine ⟨out,⟨final,history,matched,system⟩,⟨(result_agreement c agree).symm.trans serial.point,
    (reg _).trans serial.status,agree.pc.symm.trans serial.pc,(reg _).trans serial.sp,
    fun i => (reg _).trans (serial.regs i),⟨(reg _).trans serial.platform.1,(reg _).trans serial.platform.2⟩,
    fun p held noStack noOutput => (agree.memory p held).symm.trans (serial.memory p noStack noOutput)⟩,?_⟩
  intro event seen access member
  obtain ⟨a,accessed,rfl⟩ := List.mem_map.mp member
  exact full_accesses path r o event seen a accessed

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := fun {_} c => c.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun _ env events out => SailExecution env events out
  costed := fun _ env _ events out cost => SailExecution env events out ∧ cost = events.length
  samePublic := fun c d => SamePublic c.cpu d.cpu

namespace bls_psi2

def requirements : Stateless.Requirements := specification.requirements

attribute [local irreducible] affineCPU fullTrace in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨a,_,events,bound,path,_,r,_⟩ := affine_pair c c ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨u,o⟩ := outer path r
    obtain ⟨out,scheduled,result,allowed⟩ := realize c env path r o
    exact ⟨out,fullTrace c.cpu a u events,scheduled,full_bound c.cpu a u events bound,result,allowed⟩
  · intro base c d envC envD same _
    obtain ⟨a,b,events,_,pc,pd,rc,rd⟩ := affine_pair c d same
    obtain ⟨u,x⟩ := outer pc rc
    obtain ⟨v,y⟩ := outer pd rd
    obtain ⟨left,hc,_,_⟩ := realize c envC pc rc x
    obtain ⟨right,hd,_,_⟩ := realize d envD pd rd y
    have matching := full_trace_public rc rd x y same events
    have delivered : SailExecution envD (fullTrace c.cpu a u events) right := by
      rw [matching]
      exact hd
    let trace := fullTrace c.cpu a u events
    exact ⟨left,right,trace,trace.length,⟨hc,rfl⟩,⟨delivered,rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_psi2
end Crypto.BlsPsi2.RISCV64
