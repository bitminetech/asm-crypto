import Proofs.BlsG1AddSelect.ARMSerial
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG1AddSelect.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG1Add.ARM64 hiding Invocation layout scopeAt
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.BlsG1Double.ARM64 (protectedRegister)

def Invocation.Environment {base : Word} (c : Invocation base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

structure Result {base : Word} (c : Invocation base) (out : State) : Prop where
  value : pointValue out.mem (layout c.cpu).out = (reference (firstPoint c.cpu) (secondPoint c.cpu)).1
  infinity : pointValue out.mem (layout c.cpu).work = (reference (firstPoint c.cpu) (secondPoint c.cpu)).2
  sp : out.sp = c.cpu.sp
  ret : out.pc = c.cpu.readReg64 .lr
  status : out.readReg64 .x0 = 0#64
  live : out.status = .Running
  regs : ∀ r : BitVec 5, 18 ≤ r.toNat → out.readReg64 (.gpr r) = c.cpu.readReg64 (.gpr r)
  platform : out.vregs = c.cpu.vregs ∧ out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(pointRegion (layout c.cpu).out).Contains p →
    ¬(layout c.cpu).infinity.Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem event_length (code : List Arm64.Instr) (s : State) :
    (decodedEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons _ rest ih => simp only [decodedEvents, List.length_cons, ih]

private theorem loop_count (s : State) (n : Nat) :
    (loopTrace s n).length = n * selectionIteration.length := by
  induction n with
  | zero => rfl
  | succ k ih => rw [loopTrace, List.length_append, event_length, ih, Nat.succ_mul]

def stepsBound : Nat :=
  selectorEntryCode.length + predicateCode.length + poolLoad.length + materialize.length + loopSetup.length +
    9 * selectionIteration.length + selectorReturnCode.length

theorem serial_count {base : Word} {s : State} {events : List InstructionObservation}
    (record : Transcript base s events) : events.length = stepsBound := by
  obtain ⟨_,suffix,rfl⟩ := record.body
  obtain ⟨_, _, _, prep, control, tail, rfl⟩ := suffix.stages
  obtain ⟨_, _, _, _, scan, pool, fill, setup, rfl⟩ := prep.stages
  simp only [List.length_append, scan.event_count, pool.event_count, fill.event_count,
    setup.event_count, control, loop_count, tail, event_length, stepsBound]
  omega

private theorem transport {base : Word} (c : Invocation base) {serialOut actual : State}
    (cpu : CPUProjection serialOut = CPUProjection actual)
    (memory : SameCellsOn (scopeAt base c.cpu).protected serialOut.mem actual.mem)
    (result : SerialResult c.cpu serialOut)
    (platform : Crypto.AES128CTR.ARM64.RegisterFrame protectedRegister c.cpu serialOut) :
    Result c actual := by
  have read (reg : Arm64.Reg) : actual.readReg64 reg = serialOut.readReg64 reg := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 reg) cpu).symm
  have output := point_agrees serialOut.mem actual.mem _ c.resources.out
    (fun p hit => memory p (.inr (c.resources.out_inside p hit)))
  have scratch := point_agrees serialOut.mem actual.mem _ (infinity_valid c.resources)
    (fun p hit => memory p (.inr (infinity_inside c.resources p hit)))
  refine ⟨output.symm.trans result.value,scratch.symm.trans result.infinity,
    (congrArg State.sp cpu).symm.trans result.sp,(congrArg State.pc cpu).symm.trans result.ret,
    (read .x0).trans result.status,(congrArg State.status cpu).symm.trans result.live,fun r hr => (read _).trans (result.regs r hr),
    ⟨(congrArg State.vregs cpu).symm.trans platform.vectors,
      (congrArg State.fpsr cpu).symm.trans platform.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans platform.threadPointer⟩,?_⟩
  intro p protectedByte outsideOut outsideScratch
  exact (memory p protectedByte).symm.trans (result.frame p outsideOut outsideScratch)

private theorem run_call {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Transcript base c.cpu events ∧ Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) env 0 c.cpu events out ∧
      Result c out ∧ ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  obtain ⟨serialOut, events, path, transcript, result⟩ := serial c
  obtain ⟨out, schedule, cpu, mem⟩ := path.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out,events,transcript,schedule,transport c cpu mem result (family_platform path),
    path.borrowed_accesses c.permissions⟩

structure SamePublic (s t : State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  first : s.readReg64 .x0 = t.readReg64 .x0
  second : s.readReg64 .x1 = t.readReg64 .x1
  work : s.readReg64 .x2 = t.readReg64 .x2
  ret : s.readReg64 .lr = t.readReg64 .lr

private theorem paired {base : Word} {s t : State} {e f : List InstructionObservation}
    (same : SamePublic s t) (a : Transcript base s e) (b : Transcript base t f) : e = f := by
  obtain ⟨_,left,rfl⟩ := a.body
  obtain ⟨_,right,rfl⟩ := b.body
  have sa := selector_entry s
  have sb := selector_entry t
  have later : SelectorPublic (selectorBody s) (selectorBody t) :=
    ⟨sa.pc.trans ((congrArg (·+8#64) same.pc).trans sb.pc.symm),sa.sp.trans (same.sp.trans sb.sp.symm),
      sa.first.trans (same.first.trans sb.first.symm),sa.second.trans (same.second.trans sb.second.symm),
      sa.dst.trans ((congrArg (·+576#64) same.work).trans sb.dst.symm),sa.work.trans (same.work.trans sb.work.symm),
      sa.link.trans (same.ret.trans sb.link.symm)⟩
  rw [selector_entry_public same.pc same.sp,selector_public later left right]

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun c => scopeAt _ c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => stepsBound
  scheduled := fun {base} c env events out => Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_g1_add_select

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, transcript, schedule, result, grants⟩ := run_call c env
    exact ⟨out,events,schedule,(serial_count transcript).le,result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ grants e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA,e,traceA,runA,_,_⟩ := run_call a envA
    obtain ⟨outB,f,traceB,runB,_,_⟩ := run_call b envB
    rw [← paired same traceA traceB] at runB
    exact ⟨outA,outB,e,e.length,⟨runA,rfl⟩,⟨runB,rfl⟩⟩

#print axioms equal

end bls_g1_add_select

end Crypto.BlsG1AddSelect.ARM64
