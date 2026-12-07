import Proofs.BlsPsi.RISCVBound
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsPsi2 (readState)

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
  value : readState out.mem (resultArea c.cpu).base = reference (originalPoint c.cpu)
  status : out.reg 10 = 0#64
  returns : out.pc = c.cpu.reg 1
  stack : out.reg 2 = c.cpu.reg 2
  regs : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : out.reg 3 = c.cpu.reg 3 ∧ out.reg 4 = c.cpu.reg 4
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(resultArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

def trace (s : CPU) (affine coords : List (List Access)) (last : CPU) : List (List Access) :=
  affineTrace s ++ affine ++ coords ++ tailTrace last

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem realize {base : Addr} (c : Invocation base) (env : c.Environment) {a u : CPU}
    {affineEvents coordinateEvents : List (List Access)}
    (affine : Crypto.BlsG2Affine.RISCV64.Native (affineCall c) (affineCPU c.cpu) affineEvents a)
    (coords : CoordinateRun c a u coordinateEvents) :
    ∃ actual, SailExecution env (trace c.cpu affineEvents coordinateEvents u) actual ∧
      Result c actual ∧ ∀ event ∈ trace c.cpu affineEvents coordinateEvents u,
        ∀ access ∈ event.map memoryEvent, CallAccess (scope base c.cpu) access := by
  obtain ⟨tail,serial⟩ := complete_tail coords.result
  have path : Native c c.cpu (trace c.cpu affineEvents coordinateEvents u) (finishedCPU (afterSelect u)) := by
    simpa only [trace,List.append_assoc] using Native.append (.wrapper (Context.initial c) (through_affine_setup c))
      (.append (.affine affine) (.append coords.path tail))
  obtain ⟨final,out,history,matched,system,agree⟩ :=
    path.retire env.schedule 0 (BorrowAgreement.refl _ _) env.ram env.board env.initial
  have point : readState out.mem (resultArea c.cpu).base =
      readState (finishedCPU (afterSelect u)).mem (resultArea c.cpu).base :=
    point_agree c.result.extent (fun p fit => (agree.memory p (.inr (.inl fit))).symm)
  have reg (r : Reg) : out.reg r = (finishedCPU (afterSelect u)).reg r := by simp only [CPU.reg,agree.registers]
  refine ⟨out,⟨final,history,matched,system⟩,⟨point.trans serial.point,(reg _).trans serial.status,
    agree.pc.symm.trans serial.ret,(reg _).trans serial.stack,
    fun i => (reg _).trans (serial.regs i),⟨(reg _).trans serial.platform.1,(reg _).trans serial.platform.2⟩,
    fun p held noStack noOutput => (agree.memory p held).symm.trans (serial.memory p noStack noOutput)⟩,?_⟩
  intro event seen access member
  obtain ⟨recorded,accessed,rfl⟩ := List.mem_map.mp member
  exact path.borrowed event seen recorded accessed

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

namespace bls_psi

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨a,_,affineEvents,bound,affine,_,serial,_⟩ := affine_pair c c ⟨rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨u,coords,done⟩ := through_coordinates (affine_returned affine serial) serial
    obtain ⟨out,scheduled,result,allowed⟩ := realize c env affine done
    have number : (trace c.cpu affineEvents coords u).length ≤ instructionBound := by
      simp only [trace,instructionBound,List.length_append]
      have h := affine_prefix_bound c.cpu
      have b := coordinates_bound done
      have t := tail_bound u
      omega
    exact ⟨out,trace c.cpu affineEvents coords u,scheduled,number,result,allowed⟩
  · intro base c d envC envD same _
    obtain ⟨a,b,affineEvents,_,pc,pd,rc,rd⟩ := affine_pair c d same
    have leftAffine := affine_returned pc rc
    have rightAffine := affine_returned pd rd
    obtain ⟨u,coordsC,runC⟩ := through_coordinates leftAffine rc
    obtain ⟨v,coordsD,runD⟩ := through_coordinates rightAffine rd
    obtain ⟨left,hc,_,_⟩ := realize c envC pc runC
    obtain ⟨right,hd,_,_⟩ := realize d envD pd runD
    have matching : trace c.cpu affineEvents coordsC u = trace d.cpu affineEvents coordsD v := by
      rw [trace,trace,affine_setup_same same,coordinate_run_public runC runD leftAffine rightAffine same.2.1,
        complete_tail_public runC.result runD.result same]
    rw [← matching] at hd
    exact ⟨left,right,trace c.cpu affineEvents coordsC u,_,⟨hc,rfl⟩,⟨hd,rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_psi
end Crypto.BlsPsi.RISCV64
