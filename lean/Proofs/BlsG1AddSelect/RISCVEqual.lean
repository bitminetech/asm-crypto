import Proofs.BlsG1AddSelect.RISCVOutput
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1AddSelect.RISCV64

open Crypto.Baseline
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.BlsG1Add (riscvSelectInstructions)
open Crypto.BlsG1Add.RISCV64 hiding Invocation layout scopeAt Path firstPoint secondPoint
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (PublicFlow)

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (scopeAt base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeAt base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  text : RAMWindow base (byteLength riscvSelectInstructions+2)
  data : ∀ p, (scopeAt base c.cpu).protected p → RAMWindow p 1

def Execution {base : Addr} (c : Invocation base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ machine, SailRun env.schedule 0 env.machine c.cpu events machine out ∧
    StateAgrees machine out ∧ SystemRegistersAgree env.machine machine

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : pointValue out.mem (layout c.cpu).out = (reference (firstPoint c.cpu) (secondPoint c.cpu)).1
  infinity : pointValue out.mem (layout c.cpu).work = (reference (firstPoint c.cpu) (secondPoint c.cpu)).2
  ret : out.pc = c.cpu.reg 1
  status : out.reg 10#5 = 0#64
  saved : ∀ r, protectedInt r → out.reg r = c.cpu.reg r
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(pointRegion (layout c.cpu).out).Contains p →
    ¬(layout c.cpu).infinity.Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem schedule {base : Addr} (c : Invocation base) (env : c.Environment)
    {out : CPU} {events : List (List Access)} (path : Path base c.cpu events out) (serial : SerialResult c.cpu out) :
    ∃ final, Execution c env events final ∧ Result c final ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base c.cpu) (memoryEvent a) := by
  have rights := path.borrowed_accesses c.permissions
  have held (i : Nat) (hi : i < byteLength riscvSelectInstructions+2) :
      (scopeAt base c.cpu).protected (base+BitVec.ofNat 64 i) :=
    .inl (.inl (caller_region_contains_offset (code base) c.codeValid i hi))
  have within : ∀ e ∈ events, ∀ a ∈ e, a.Within (scopeAt base c.cpu).protected := by
    intro e he a ha
    exact within_scope (rights e he a ha)
  obtain ⟨actual,walk,agreement⟩ :=
    path.scheduled env.schedule 0 (BorrowAgreement.refl _ _) within (fun i hi => held i (by omega))
  have scheduleCode : ScheduledCode env.schedule riscvSelectInstructions base c.cpu := by
    refine ⟨c.placement.image,⟨env.text,c.placement.exec,selector_sail.packed⟩,fun i hi => held i (by omega),?_⟩
    intro tick cpu ready
    have cells (i : Nat) (inside : i < byteLength riscvSelectInstructions+2) :=
      env.schedule.preserves tick cpu _ (held i inside)
    exact (canExec_cells_eq _ _ _ _ cells).symm.trans ready
  obtain ⟨machine,sail,view,system⟩ := walk.to_sail selector_sail scheduleCode env.data rights env.board env.initial
  have output := point_agrees _ _ _ c.resources.out (fun p hit => (agreement.memory p (.inr (c.resources.out_inside p hit))).symm)
  have scratch := point_agrees _ _ _ (infinity_valid c.resources)
    (fun p hit => (agreement.memory p (.inr (infinity_inside c.resources p hit))).symm)
  have reg (r : Reg) : actual.reg r = out.reg r := by simp only [CPU.reg,agreement.registers]
  exact ⟨actual,⟨machine,sail,view,system⟩,⟨output.trans serial.value,scratch.trans serial.infinity,
    agreement.pc.symm.trans serial.ret,(reg _).trans serial.status,fun r hr => (reg r).trans (serial.saved r hr),
    fun p granted noOut noScratch => (agreement.memory p granted).symm.trans (serial.frame p noOut noScratch)⟩,rights⟩

private theorem scan_count (comparison : Bool) (s : CPU) (n : Nat) :
    (scanTrace comparison s n).length = n*(scanCode comparison).length := by
  induction n with
  | zero => simp [scanTrace]
  | succ n ih => simp only [scanTrace, List.length_append, observations_length, aesOps,
      List.length_map, ih, Nat.succ_mul]

private theorem fill_count (s : CPU) (n : Nat) : (fillTrace s n).length = n*fillCode.length := by
  induction n with
  | zero => simp [fillTrace]
  | succ n ih => simp only [fillTrace, List.length_append, observations_length, aesOps,
      List.length_map, ih, Nat.succ_mul]

private theorem loop_count (s : CPU) (n : Nat) : (loopTrace s n).length = n * iterationCode.length := by
  induction n with
  | zero => simp [loopTrace]
  | succ n ih => simp only [loopTrace, List.length_append, observations_length, aesOps,
      List.length_map, ih, Nat.succ_mul]

private def probeCount (p : Probe) := p.setup.length+6*(scanCode p.compare).length+p.finish.length

def stepBound :=
  selectorEntryCode.length + probeCount .sameS+probeCount .sameU+probeCount .secondZero+probeCount .firstZero+
  setupFill.length+6*fillCode.length+setupLoop.length+18 * iterationCode.length+selectorReturn.length

theorem trace_count (s : CPU) : (trace s).length = stepBound := by
  simp only [stepBound, trace, selectTrace, prepTrace, scanTraceAll, probeTrace, probeCount, List.length_append,
    observations_length, aesOps, List.length_map, scan_count, fill_count, loop_count]
  omega

private theorem paired {s t : CPU} (same : PublicFlow [0,1,2,10,11,12] s t) : trace s = trace t := by
  have stateA := selector_entry s
  have stateB := selector_entry t
  have later : PublicFlow selectorRegisters (selectorBody s) (selectorBody t) := by
    refine ⟨stateA.pc.trans ((congrArg (·+6#64) same.pc).trans stateB.pc.symm),?_⟩
    intro r present
    simp only [selectorRegisters,List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (Crypto.RISCV64.reg_zero (selectorBody s)).trans (Crypto.RISCV64.reg_zero (selectorBody t)).symm
    · exact stateA.link.trans ((same.regs _ (by decide)).trans stateB.link.symm)
    · exact stateA.stack.trans ((same.regs _ (by decide)).trans stateB.stack.symm)
    · exact stateA.first.trans ((same.regs _ (by decide)).trans stateB.first.symm)
    · exact stateA.second.trans ((same.regs _ (by decide)).trans stateB.second.symm)
    · exact stateA.result.trans ((congrArg (·+576#64) (same.regs _ (by decide))).trans stateB.result.symm)
    · exact stateA.work.trans ((same.regs _ (by decide)).trans stateB.work.symm)
  have headerEvents : observations (aesOps selectorEntryCode) s = observations (aesOps selectorEntryCode) t := by
    change ([ [.fetch s.pc 2], [.fetch (s.pc+2#64) 4] ] : List (List Access)) =
      [ [.fetch t.pc 2], [.fetch (t.pc+2#64) 4] ]
    rw [same.pc]
  rw [trace,trace,headerEvents,selector_public later]

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun c => scopeAt _ c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => stepBound
  scheduled := fun c env events out => Execution c env events out
  costed := fun c env _ events out cost => Execution c env events out ∧ cost = events.length
  samePublic a b := PublicFlow [0,1,2,10,11,12] a.cpu b.cpu

namespace bls_g1_add_select

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    have checked := serial c
    obtain ⟨out,walk,result,rights⟩ := schedule c env checked.1 checked.2
    refine ⟨out,_,walk,(trace_count c.cpu).le,result,?_⟩
    intro e place a seen
    obtain ⟨access,mem,rfl⟩ := List.mem_map.mp seen
    exact rights e place access mem
  · intro base a b envA envB same _
    have sa := serial a
    have sb := serial b
    obtain ⟨outA,walkA,_,_⟩ := schedule a envA sa.1 sa.2
    obtain ⟨outB,walkB,_,_⟩ := schedule b envB sb.1 sb.2
    rw [← paired same] at walkB
    exact ⟨outA,outB,trace a.cpu,_,⟨walkA,rfl⟩,⟨walkB,rfl⟩⟩

#print axioms equal

end bls_g1_add_select

end Crypto.BlsG1AddSelect.RISCV64
