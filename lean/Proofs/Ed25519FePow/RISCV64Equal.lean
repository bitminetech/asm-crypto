import Proofs.Ed25519FePow.RISCV64FreshAmbient
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees OpSchedule SystemRegistersAgree)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace NativeOp nativeInstruction observePolyCode
  observePolyCode_length powerOutputCode)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlot allPerm_eq_of_perm)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def instructionBound : Nat := 255 * 500 + 54

private theorem child_count (square : Bool) (s : CPU) : (childEvents square s).length ≤ 240 := by
  simp only [childEvents, List.length_append, observePolyCode_length]
  cases square <;> decide +kernel

private theorem round_count (e : Nat) (i : Fin 255) (s : CPU) : (roundEvents e i s).length ≤ 500 := by
  have a := child_count true s
  have b := child_count false (probed s)
  have probe : (probeEvents (mulOutput true s)).length = 7 := rfl
  have copy : powerSquareCopy.length = 8 := by decide
  simp only [roundEvents, joinedEvents, List.length_append, List.length_cons, List.length_nil, probe]
  split
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · simp only [observePolyCode_length, copy]
    omega

private theorem loop_count (e : Nat) (s : CPU) (n : Nat) : (loopEvents e s n).length ≤ n * 500 := by
  induction n with
  | zero => simp only [loopEvents, List.length_nil, Nat.zero_mul, Nat.le_refl]
  | succ n ih =>
    rw [loopEvents, List.length_append]
    have h := round_count e ⟨254 - n, by omega⟩ (iterate s n)
    omega

private theorem exit_count (s : CPU) : (exitEvents s).length = 24 := by
  simp only [exitEvents, List.length_append, observePolyCode_length]
  decide +kernel

def completeEvents {base : Addr} (c : Invocation base) (n : Nat) :=
  (observePolyCode powerSetup c.cpu ++ loopEvents (exponentValue c.cpu) (entered c.cpu) n) ++
    exitEvents (iterate (entered c.cpu) n)

def completeState {base : Addr} (c : Invocation base) (n : Nat) :=
  returned (iterate (entered c.cpu) n)

private theorem complete_count {base : Addr} (c : Invocation base) (n : Nat) (bound : n ≤ 255) :
    (completeEvents c n).length ≤ instructionBound := by
  have count := loop_count (exponentValue c.cpu) (entered c.cpu) n
  have setup : powerSetup.length = 30 := by decide +kernel
  simp only [completeEvents, List.length_append, observePolyCode_length, exit_count, setup, instructionBound]
  omega

structure SerialResult {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  exactBytes : fieldAt out (call.cpu.reg 12#5) =
    foldedReference (fieldAt call.cpu (call.cpu.reg 10#5)) (fieldAt call.cpu (call.cpu.reg 11#5))
  value : RepresentsPower (fieldAt call.cpu (call.cpu.reg 10#5)) (fieldAt call.cpu (call.cpu.reg 11#5))
    (fieldAt out (call.cpu.reg 12#5))
  status : out.reg 10#5 = 0#64
  stack : out.reg 2#5 = call.cpu.reg 2#5
  returns : out.pc = call.cpu.reg 1#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register
  platform : ∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = call.cpu.reg r

attribute [local irreducible] entered iterate completeState

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem serial_run {base : Addr} (c : Invocation base) (n : Nat) (final : n = 255) :
    BorrowedSailTrace (scope base c.cpu).protected c.cpu (completeEvents c n) (completeState c n) ∧
      SerialResult c (completeState c n) := by
  let s := entered c.cpu
  let last := iterate s n
  have start := entry_start c
  have loop := iterate_exact start (entry_one c.cpu) n (by omega)
  have prior := (entry_trace c).append loop.trace
  have ready : last.pc = base + 138#64 := by
    have stop : ¬ n < 255 := by omega
    simpa only [stop, if_false] using loop.pc
  have writable (p : Addr) (inside : (outputRegion c.cpu).Contains p) : last.mem.canWrite p 1 = true := by
    change last.mem.allPerm (fun x => x.w && !x.x) p 1 = true
    rw [allPerm_eq_of_perm prior.permissions]
    exact c.outputWrite p inside
  have savedWords (i : Fin 13) : last.mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (frameSlot i.val).register := by
    have cells (j : Fin 8) :
        last.mem.cells (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) =
          s.mem.cells (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) :=
      loop.kept _ (saved_cells_outside c.cpu s start.working.stack i j).2
    exact (read64_eq_of_cells _ cells).trans (entry_saved c i)
  have facts := return_facts loop.work savedWords
  have exactBytes : fieldAt (returned last) (c.cpu.reg 12#5) =
      foldedReference (fieldAt c.cpu (c.cpu.reg 10#5)) (fieldAt c.cpu (c.cpu.reg 11#5)) := by
    rw [facts.output, loop.value, entry_original c, final, (short_prefixes _).1]
    rfl
  have exactResidue : RepresentsPower (fieldAt c.cpu (c.cpu.reg 10#5))
      (fieldAt c.cpu (c.cpu.reg 11#5)) (fieldAt (returned last) (c.cpu.reg 12#5)) := by
    rw [exactBytes]
    exact foldedReference_rfc _ _ c.exponentFits
  unfold completeState completeEvents
  refine ⟨prior.append (exit_trace loop.work ready writable),
    ⟨exactBytes, exactResidue, facts.status, facts.stack, facts.pc, facts.saved, ?_⟩⟩
  intro r hr
  exact (keep_return last r hr).trans ((keep_iteration s n r hr).trans (keep_entry c.cpu r hr))

set_option maxHeartbeats 1500000 in
private theorem events_paired {base : Addr} {c d : Invocation base} (same : SamePublic c d)
    (n : Nat) (bound : n ≤ 255) : completeEvents c n = completeEvents d n := by
  have a := entry_start c
  have b := entry_start d
  have oneA := entry_one c.cpu
  have oneB := entry_one d.cpu
  have body := iterate_paired same a b oneA oneB n bound
  have left := iterate_exact a oneA n bound
  have right := iterate_exact b oneB n bound
  rw [completeEvents, completeEvents, entry_paired same, body,
    exit_paired same left.work right.work (left.pc.trans right.pc.symm)]

structure Call.Environment {base : Addr} (call : Call base) where
  schedule : MemorySchedule (scope base call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base call.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu

structure Call.PubliclyAgrees {base : Addr} (a b : Call base) : Prop where
  stack : a.cpu.reg 2#5 = b.cpu.reg 2#5
  input : a.cpu.reg 10#5 = b.cpu.reg 10#5
  exponent : a.cpu.reg 11#5 = b.cpu.reg 11#5
  output : a.cpu.reg 12#5 = b.cpu.reg 12#5
  link : a.cpu.reg 1#5 = b.cpu.reg 1#5
  exponentBytes : fieldAt a.cpu (a.cpu.reg 11#5) = fieldAt b.cpu (b.cpu.reg 11#5)

structure Result {base : Addr} (call : Call base) (out : CPU) : Prop where
  exactBytes : fieldAt out (call.cpu.reg 12#5) =
    foldedReference (fieldAt call.cpu (call.cpu.reg 10#5)) (fieldAt call.cpu (call.cpu.reg 11#5))
  value : RepresentsPower (fieldAt call.cpu (call.cpu.reg 10#5)) (fieldAt call.cpu (call.cpu.reg 11#5))
    (fieldAt out (call.cpu.reg 12#5))
  status : out.reg 10#5 = 0#64
  stack : out.reg 2#5 = call.cpu.reg 2#5
  returns : out.pc = call.cpu.reg 1#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register
  platform : ∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = call.cpu.reg r
  shared : ∀ p, (scope base call.cpu).shared p → ¬(scope base call.cpu).exclusive p →
    out.mem.cells p = call.cpu.mem.cells p

def scheduled {base : Addr} (call : Call base) (env : call.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  (∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule 0
      env.machine call.cpu events next out ∧ StateAgrees next out ∧ SystemRegistersAgree env.machine next) ∧
    ∃ serial, BorrowedSailTrace (scope base call.cpu).protected call.cpu events serial ∧
      ∀ p, ¬(scope base call.cpu).exclusive p → serial.mem.cells p = call.cpu.mem.cells p

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} call => scope base call.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := scheduled
  costed := fun call env profile events out units => scheduled call env events out ∧ units = (events.map profile).sum
  samePublic := Call.PubliclyAgrees

open Crypto.BlsFpSqrt.ARM64.Restricted (view)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_register view_pc)

private theorem paired_clipped {base : Addr} {a b : Call base} (same : a.PubliclyAgrees b) :
    SamePublic a.clipped b.clipped := by
  refine ⟨same.stack, same.input, same.exponent, same.output, same.link, ?_⟩
  change fieldAt (view (scope base a.cpu) a.cpu) (a.cpu.reg 11#5) =
    fieldAt (view (scope base b.cpu) b.cpu) (b.cpu.reg 11#5)
  simpa only [field_view] using same.exponentBytes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem lift_result {base : Addr} (call : Call base) (env : call.Environment)
    {small : CPU} {events} (trace : BorrowedSailTrace (scope base call.clipped.cpu).protected call.clipped.cpu events small)
    (result : SerialResult call.clipped small) :
    ∃ out, scheduled call env events out ∧ Result call out ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (scope base call.cpu) a := by
  have initial : call.clipped.cpu = view (scope base call.cpu) call.cpu := rfl
  have owned : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base call.cpu) (memoryEvent a) := by
    simpa only [initial, scope_view] using trace.accesses call.clipped.permissions
  have observe :
    (scope base call.clipped.cpu).protected = (scope base call.cpu).protected := rfl
  obtain ⟨serial, full, same, frame⟩ := restore_trace (scope := scope base call.cpu) (observe ▸ trace) call.cpu initial
  obtain ⟨next, out, run, agrees, state, system⟩ :=
    full.schedule env.schedule 0 call.cpu (BorrowAgreement.refl _ _) env.machine env.board env.initial
  have regs (r : Reg) : out.reg r = small.reg r := by
    rw [same, view_register]
    unfold CPU.reg
    rw [state.registers]
  have output : fieldAt out (call.cpu.reg 12#5) = fieldAt small (call.cpu.reg 12#5) := by
    rw [same, field_view]
    exact field_eq_cells _ _ _ (fun j =>
      (state.memory _ (.inr (.inr (caller_region_contains_offset _ call.outputRAM.noWrap j.val j.isLt)))).symm)
  have value := result.exactBytes
  have residue := result.value
  rw [initial, view_register, field_view, field_view] at value residue
  have pc := result.returns
  rw [same, view_pc, initial, view_register] at pc
  refine ⟨out, ⟨⟨next, run, agrees, system⟩, serial, full, frame⟩, ?_, ?_⟩
  · refine ⟨output.trans value, ?_, (regs _).trans result.status, (regs _).trans result.stack,
      state.pc.symm.trans pc, fun i => (regs _).trans (result.saved i),
      fun r h => (regs _).trans (result.platform r h), fun p shared apart => ?_⟩
    · rw [output]
      exact residue
    · exact (state.memory p (.inl shared)).symm.trans (frame p apart)
  · intro e found a member
    obtain ⟨native, inStep, rfl⟩ := List.mem_map.mp member
    exact owned e found native inStep

set_option maxRecDepth 8192 in
private theorem complete : specification.Complete := by
  intro base call env
  obtain ⟨path, result⟩ := serial_run call.clipped 255 rfl
  obtain ⟨out, ran, holds, owned⟩ := lift_result call env path result
  exact ⟨out, completeEvents call.clipped 255, ran, complete_count call.clipped 255 (by decide), holds, owned⟩

set_option maxRecDepth 8192 in
private theorem timing : specification.Timing := by
  intro base a b envA envB same profile
  obtain ⟨left, resultA⟩ := serial_run a.clipped 255 rfl
  obtain ⟨right, resultB⟩ := serial_run b.clipped 255 rfl
  have paired := events_paired (paired_clipped same) 255 (by decide)
  obtain ⟨outA, runA, _⟩ := lift_result a envA left resultA
  obtain ⟨outB, runB, _⟩ := lift_result b envB right resultB
  let events := completeEvents a.clipped 255
  have second : scheduled b envB (completeEvents a.clipped 255) outB := by rw [paired]; exact runB
  exact ⟨outA, outB, events, (events.map profile).sum, ⟨runA, rfl⟩, ⟨second, rfl⟩⟩

namespace ed25519_fe_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ _ => 1) (fun h => h.1)

#print axioms equal

end ed25519_fe_pow
end Crypto.Ed25519.FePow.RISCV64
