import Proofs.BlsMillerDouble.RISCVSerial
import Proofs.BlsMiller.RISCVTransport

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1050000

namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsMiller (Inputs)
open Crypto.BlsMiller.RISCV64 (Resources clipped clipped_original Path scopeAt SailPlacement
  view_value output_agrees)
open Crypto.BlsG2Double (pointValue)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsMillerDouble.Image (riscvReturnFetchSuffix riscvInstructions)

def scope (s : CPU) := scopeAt false s (locations s) 816
noncomputable def clip (s : CPU) := clipped false s (locations s) 816

structure Caller (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  resources : Resources false cpu (locations cpu) 816
  inputs : Inputs (locations cpu) cpu.mem
  link : (cpu.reg 1).toNat % 2 = 0
  fetchSuffix : ∀ i, (fits : i < riscvReturnFetchSuffix.size) →
    cpu.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i)) =
      riscvReturnFetchSuffix[i].toBitVec

structure Caller.Environment {base : Addr} (c : Caller base) where
  schedule : MemorySchedule (scope c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : SailPlacement false c.cpu (scope c.cpu)

def SailExecution {base : Addr} (c : Caller base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ machine, SailRun env.schedule 0 env.machine c.cpu events machine out ∧
    StateAgrees machine out ∧ SystemRegistersAgree env.machine machine

def SerialFrame {base : Addr} (c : Caller base) (es : Trace) : Prop :=
  ∃ out, Path false c.cpu c.cpu es out ∧ Outcome c.cpu out ∧
    ∀ p, ¬(scope c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

def Execution {base : Addr} (c : Caller base) (env : c.Environment) (es : Trace) (out : CPU) : Prop :=
  SailExecution c env es out ∧ SerialFrame c es

structure Result {base : Addr} (c : Caller base) (out : CPU) : Prop where
  outcome : Outcome c.cpu out
  frame : ∀ p, (scope c.cpu).protected p → ¬(scope c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

theorem lift_outcome {s t : CPU} (h : Outcome (clip s) (BlsFp6Mul.RISCV64.view (scope s) t)) :
    Outcome s t := by
  have orig := clipped_original false s (locations s) 816
  have line := h.line
  have point := h.point
  change pointValue _ (locations s).line = (result (locations s) (clipped false s (locations s) 816).mem).line at line
  change pointValue _ (locations s).t = (result (locations s) (clipped false s (locations s) 816).mem).point at point
  rw [view_value,orig.double] at line point
  exact ⟨h.status,h.link,h.stack,h.preserved,h.platform,line,point⟩

theorem move_outcome {base : Addr} {s t : CPU} (c : Caller base)
    (h : Outcome c.cpu s) (agr : BorrowAgreement (scope c.cpu).protected s t)
    (frame : ∀ p, ¬(scope c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p) : Result c t := by
  have reg (r : Reg) : t.reg r = s.reg r := by simp only [CPU.reg,agr.registers]
  have valid := c.resources.bounds.space.valid
  refine ⟨⟨(reg _).trans h.status,agr.pc.symm.trans h.link,(reg _).trans h.stack,
      fun i => (reg _).trans (h.preserved i),
      ⟨(reg _).trans h.platform.1,(reg _).trans h.platform.2⟩,?_,?_⟩,
    fun p grant away => (agr.memory p grant).symm.trans (frame p away)⟩
  · exact (output_agrees (scope := scope c.cpu) agr (valid.valid .line)
      (fun _ hit => .inr (.inr (.inl hit)))).trans h.line
  · exact (output_agrees (scope := scope c.cpu) agr (valid.valid .state)
      (fun _ hit => .inr (.inl hit))).trans h.point

theorem execute {base : Addr} (c : Caller base) (env : c.Environment) :
    ∃ final es, Execution c env es final ∧ Result c final ∧ Transcript (clip c.cpu) es ∧
      ∀ e ∈ es, ∀ a ∈ e, CallAccess (scope c.cpu) (memoryEvent a) := by
  have orig := clipped_original false c.cpu (locations c.cpu) 816
  obtain ⟨localOut,es,path,res,record⟩ :=
    serial (s := clip c.cpu) c.resources.clip (orig.inputs c.inputs) c.link
  obtain ⟨physical,raw,viewed,unchanged,rights⟩ := c.resources.transport path
  rw [viewed] at res
  have value := lift_outcome (s := c.cpu) (t := physical) res
  obtain ⟨actual,walk,agreement⟩ := raw.scheduled (scope := scope c.cpu) env.schedule 0
    c.resources.placed env.placement.held (BorrowAgreement.refl _ _) rights
  obtain ⟨machine,sail,stateAgreement,system⟩ := walk.to_sail env.placement rights env.board env.initial
  exact ⟨actual,es,⟨⟨machine,sail,stateAgreement,system⟩,physical,raw,value,unchanged⟩,
    move_outcome c value agreement unchanged,record,rights⟩

theorem clip_flag (s : CPU) :
    infinity (locations (clip s)) (clip s).mem = infinity (locations s) s.mem :=
  (clipped_original false s (locations s) 816).infinity

theorem clip_count (s : CPU) : traceBound (clip s) = traceBound s := by
  unfold traceBound
  rw [clip_flag]

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Unit
  scope := fun c => scope c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c => Result c
  stepBound := fun c => traceBound c.cpu
  scheduled := fun c env events out => Execution c env events out
  costed := fun c env _ events out cost => Execution c env events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_miller_double
def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out,es,walk,res,record,rights⟩ := execute c env
    refine ⟨out,es,walk,(record.count.trans (clip_count c.cpu)).le,res,?_⟩
    intro e place a seen
    obtain ⟨access,member,rfl⟩ := List.mem_map.mp seen
    exact rights e place access member
  · intro base a b envA envB same _
    obtain ⟨outA,es,walkA,_,left,_⟩ := execute a envA
    obtain ⟨outB,fs,walkB,_,right,_⟩ := execute b envB
    change SamePublic a.cpu b.cpu at same
    have localPublic : SamePublic (clip a.cpu) (clip b.cpu) :=
      ⟨same.pc,same.sp,same.layout,(clip_flag _).trans (same.route.trans (clip_flag _).symm)⟩
    rw [← left.public right localPublic] at walkB
    exact ⟨outA,outB,es,es.length,⟨walkA,rfl⟩,⟨walkB,rfl⟩⟩

end bls_miller_double

#print axioms lift_outcome
#print axioms move_outcome
#print axioms execute
#print axioms clip_flag
#print axioms clip_count
#print axioms bls_miller_double.equal

end Crypto.BlsMillerDouble.RISCV64
