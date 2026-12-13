import Proofs.KzgCellIndices.RISCV64Entry
import Proofs.KzgCellIndices.RISCV64Trace
import Proofs.KzgCellIndices.ReadFootprint
import Proofs.KzgCellIndices.Generated.SailKzgCellIndicesWrappedDecode
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.RISCV64.SailBorrowPlacement
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.KzgCellIndices.RISCV64

open Crypto.Baseline
open Crypto.Reference.KzgCellIndices
open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent run)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (within_scope SailTransfer)
open Crypto.Poly1305.RISCV64 (Op Replay ScheduledExecution CodeGrants execute loaded PublicFlow
  decodeChunk)

def codeRegion (base : Addr) : Region := ⟨base, 32⟩

def inputCount (s : CPU) : Nat := (loadedCount s).toNat

def countRegion (s : CPU) : Region := ⟨s.reg 11, 8⟩

def publicInput (s : CPU) : List IndexBytes :=
  inputs s.mem.read64 (s.reg 10) (inputCount s)

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (countRegion s).Contains p ∨ (indicesRegion (s.reg 10) (inputCount s)).Contains p
  exclusive _ := False

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  codeValid : (codeRegion base).Valid
  image : loaded instructions base cpu
  executable : CodeGrants instructions base cpu
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  link : (cpu.reg 1).toNat % 2 = 0
  countAligned : (cpu.reg 11).toNat % 8 = 0
  countValid : (countRegion cpu).Valid
  countReadable : ∀ p, (countRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  extent : (indicesRegion (cpu.reg 10) (inputCount cpu)).Valid
  aligned : inputCount cpu ≠ 0 → (cpu.reg 10).toNat % 8 = 0
  inputReadable : ∀ p, (indicesRegion (cpu.reg 10) (inputCount cpu)).Contains p → cpu.mem.canRead p 1 = true

structure Invocation.Environment {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (scope base call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (scope base call.cpu) (event tick s)

def savedRegs : List Reg :=
  [2#5, 3#5, 4#5, 8#5, 9#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5]

structure Result {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  value : out.reg 10 = BitVec.ofNat 64 (upstreamStatus (publicInput call.cpu))
  returns : out.pc = call.cpu.reg 1
  saved : ∀ r ∈ savedRegs, out.reg r = call.cpu.reg r
  frame : ∀ p, (scope base call.cpu).protected p → out.mem.cells p = call.cpu.mem.cells p

structure TimingProfile where
  cost : Op → CPU → Nat
  observedCost : List Access → Nat
  law : ∀ op s, cost op s = observedCost (op.accesses s)

def units : TimingProfile := ⟨fun _ _ => 1, fun _ => 1, fun _ _ => rfl⟩

def TimingProfile.traceCost (profile : TimingProfile) (events : List (List Access)) : Nat :=
  (events.map profile.observedCost).sum

inductive Costed (base : Addr) (profile : TimingProfile) {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → CPU → List Op → List (List Access) → CPU → Nat → Prop where
  | nil (tick : Nat) (s : CPU) : Costed base profile env tick s [] [] s 0
  | step {tick : Nat} {s out : CPU} {op : Op} {ops : List Op} {events : List (List Access)} {cost : Nat}
      (fetched : Crypto.Poly1305.RISCV64.fetch instructions base (s.write (env.advance tick s)) = some op)
      (grants : (op.accesses (s.write (env.advance tick s))).all (Access.permitted (env.advance tick s)) = true)
      (tail : Costed base profile env (tick + 1) (op.step (s.write (env.advance tick s))) ops events out cost) :
      Costed base profile env tick s (op :: ops) (op.accesses (s.write (env.advance tick s)) :: events) out
        (profile.cost op (s.write (env.advance tick s)) + cost)

private theorem costed {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {ops : List Op} {events : List (List Access)}
    (run : ScheduledExecution instructions base env tick s ops events out) (profile : TimingProfile) :
    Costed base profile env tick s ops events out (profile.traceCost events) := by
  induction run with
  | nil => exact .nil _ _
  | step fetched grants _ tail =>
    simp only [TimingProfile.traceCost, List.map_cons, List.sum_cons, ← profile.law]
    exact .step fetched grants tail

private theorem Costed.erase {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {ops : List Op} {events : List (List Access)} {profile : TimingProfile} {cost : Nat}
    (run : Costed base profile env tick s ops events out cost) :
    ScheduledExecution instructions base env tick s ops events out := by
  induction run with
  | nil => exact .nil _ _
  | step fetched grants _ ih => exact .step fetched grants ih

private theorem image_bytes : Crypto.Keccak256.byteLength instructions = 30 := by decide +kernel

private theorem code_held {base : Addr} (call : Invocation base) (j : Nat)
    (fits : j < Crypto.Keccak256.byteLength instructions + 2) :
    (scope base call.cpu).protected (base + BitVec.ofNat 64 j) :=
  .inl (.inl (caller_region_contains_offset _ call.codeValid j (by simpa only [codeRegion, image_bytes] using fits)))

def invocationOps (s : CPU) : List Op := (pointerCode (publicInput s)).map wrap

private theorem saved_regs_other (r : Reg) (member : r ∈ savedRegs) :
    r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 10#5 ∧ r ≠ 11#5 := by
  have allSaved : savedRegs.all (fun p => decide (p ≠ 5#5 ∧ p ≠ 6#5 ∧ p ≠ 10#5 ∧ p ≠ 11#5)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allSaved r member)

private theorem all_reads {base : Addr} (call : Invocation base) (j : Nat) (inside : j < inputCount call.cpu) :
    let address := call.cpu.reg 10 + BitVec.ofNat 64 (8 * j)
    address.toNat % 8 = 0 ∧ call.cpu.mem.canRead address 8 = true := by
  refine ⟨?_, allowed_index_read _ _ _ _ call.extent inside call.inputReadable⟩
  have aligned := call.aligned (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private abbrev Owns (borrow : BorrowScope) (events : List (List Access)) :=
  ∀ e ∈ events, ∀ a ∈ e, CallAccess borrow (memoryEvent a)

private theorem own_fetch {borrow : BorrowScope} {pc : Addr} {width : Nat}
    (code : Window borrow.protected pc width) : CallAccess borrow (memoryEvent (.fetch pc width)) :=
  ⟨fun _ ⟨j, fit, eq⟩ => eq ▸ code j fit, fun _ h => h.elim, fun _ h => h, fun _ h => h⟩

private theorem own_read {borrow : BorrowScope} {ptr : Addr}
    (data : Window borrow.protected ptr 8) : CallAccess borrow (memoryEvent (.read ptr .double)) :=
  ⟨fun _ ⟨j, fit, eq⟩ => eq ▸ data j fit, fun _ h => h.elim, fun _ h => h, fun _ h => h⟩

private theorem own_fetch_event {borrow : BorrowScope} {pc : Addr} {width : Nat}
    (code : Window borrow.protected pc width) :
    ∀ a ∈ fetchEvent pc width, CallAccess borrow (memoryEvent a) := by
  intro a hit
  obtain rfl := List.mem_singleton.mp hit
  exact own_fetch code

private theorem own_finish {borrow : BorrowScope} {pc : Addr}
    (code : Window borrow.protected pc 4) : Owns borrow (finishTrace pc) := by
  intro e hit
  simp only [finishTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl
  · exact own_fetch_event (by simpa using code.sub 0 2 (by decide))
  · exact own_fetch_event (code.sub 2 2 (by decide))

private theorem own_scan {borrow : BorrowScope} {pc : Addr}
    (code : Window borrow.protected pc 22) (indices : List IndexBytes) (ptr : Addr)
    (region : Window borrow.protected ptr (8 * indices.length)) :
    Owns borrow (scanTrace pc ptr indices) := by
  induction indices generalizing ptr with
  | nil => exact own_finish (by simpa using code.sub 0 4 (by decide))
  | cons i rest ih =>
    have words : Window borrow.protected ptr (8 * (rest.length + 1)) := region
    intro e hit
    simp only [scanTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (rfl | rfl) | hit
    · intro a bytes
      simp only [List.mem_cons, List.not_mem_nil, or_false] at bytes
      rcases bytes with rfl | rfl
      · exact own_fetch (by simpa using code.sub 0 4 (by decide))
      · exact own_read words.head
    · exact own_fetch_event (code.sub 4 4 (by decide))
    by_cases valid : indexValue i < cellsPerExtendedBlob
    · simp only [valid, if_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with (rfl | rfl | rfl) | hit
      · exact own_fetch_event (code.sub 8 2 (by decide))
      · exact own_fetch_event (code.sub 10 2 (by decide))
      · exact own_fetch_event (code.sub 12 2 (by decide))
      cases rest with
      | nil => exact own_finish (code.sub 14 4 (by decide)) e hit
      | cons j js => exact ih (ptr + 8) words.tail e (by simpa using hit)
    · simp only [valid, if_false] at hit
      exact own_finish (code.sub 18 4 (by decide)) e hit

private theorem call_accesses {base : Addr} (call : Invocation base) (events : List (List Access))
    {out : CPU} (run : Replay instructions base call.cpu (invocationOps call.cpu) events out) :
    Owns (scope base call.cpu) events := by
  let s := call.cpu
  let borrow := scope base s
  have code : Window borrow.protected base 32 := fun j h => code_held call j h
  have count : Window borrow.protected (s.reg 11) 8 := fun j h =>
    .inl (.inr (.inl (caller_region_contains_offset _ call.countValid j h)))
  have data : Window borrow.protected (s.reg 10) (8 * (publicInput s).length) := by
    rw [show (publicInput s).length = inputCount s by simp [publicInput, inputs_length]]
    exact fun j h => .inl (.inr (.inr (caller_region_contains_offset _ call.extent j h)))
  have trace := pointer_observations s
  change Crypto.Poly1305.RISCV64.observations (invocationOps s) s =
    [.fetch s.pc 2, .read (s.reg 11) .double] :: invocationTrace (s.pc + 2) (s.reg 10) (publicInput s) at trace
  rw [run.observations_eq]
  change Owns borrow (Crypto.Poly1305.RISCV64.observations (invocationOps s) s)
  rw [trace, show s.pc = base from call.pc]
  intro e hit
  rcases List.mem_cons.mp hit with rfl | hit
  · intro a member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact own_fetch (by simpa using code.sub 0 2 (by decide))
    · exact own_read count
  simp only [invocationTrace, List.mem_cons] at hit
  rcases hit with rfl | hit
  · exact own_fetch_event (code.sub 2 2 (by decide))
  split at hit <;> rename_i empty
  · exact own_finish (code.sub 22 4 (by decide)) e (by simpa [BitVec.add_assoc] using hit)
  · rcases List.mem_cons.mp hit with rfl | hit
    · exact own_fetch_event (by simpa only [BitVec.add_assoc] using code.sub 4 4 (by decide))
    · apply own_scan (code.sub 8 22 (by decide)) (publicInput s) (s.reg 10) data e
      simpa [BitVec.add_assoc] using hit

theorem run_call {base : Addr} (call : Invocation base) (env : call.Environment) :
    ∃ serial out events, Replay instructions base call.cpu (invocationOps call.cpu) events serial ∧
      ScheduledExecution instructions base env.schedule 0 call.cpu (invocationOps call.cpu) events out ∧
      events.length ≤ 5 * inputCount call.cpu + 5 ∧ Result call out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base call.cpu) (memoryEvent a) := by
  let s := call.cpu
  have countRead : s.mem.canRead (s.reg 11) 8 = true := by
    have h := Crypto.ARM64.Imported.caller_region_read s.mem (countRegion s) call.countValid
      call.countReadable 0 8 (by change 8 ≤ 8; decide)
    simpa [countRegion] using h
  obtain ⟨events, replay⟩ := pointer_native s call.pc call.image call.executable
    ⟨call.countAligned, countRead⟩ (all_reads call)
  let next := afterCount s
  have nextCount : next.reg 11 = BitVec.ofNat 64 (inputCount s) := by
    simp [next, afterCount, inputCount]
  have nextMem : next.mem = s.mem := rfl
  have nextPtr : next.reg 10 = s.reg 10 := by simp [next, afterCount]
  have nextLink : next.reg 1 = s.reg 1 := by simp [next, afterCount]
  have effect := native_outcome next (inputCount s) (loadedCount s).isLt nextCount
  simp only [nextMem, nextPtr] at effect
  have executed : run (pointerCode (publicInput s)) s = run (invocationCode (publicInput s)) next := by
    change run ([loadCount] ++ invocationCode (publicInput s)) s = _
    rw [run_append, count_effect]
  have owned := call_accesses call events replay
  obtain ⟨out, ran, agree⟩ := replay.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (owned e he a ha))
    (fun j fit => code_held call j (by omega))
  have register (r : Reg) : out.reg r = (run (pointerCode (publicInput s)) s).reg r := by
    unfold CPU.reg publicInput inputCount
    rw [agree.registers]
  have steps : events.length ≤ 5 * inputCount s + 5 := by
    rw [replay.event_count, List.length_map]
    have h := invocation_bound (publicInput s)
    change (invocationCode (publicInput s)).length + 1 ≤ 5 * inputCount s + 5
    rw [show inputCount s = (publicInput s).length by simp [publicInput, inputs_length]]
    omega
  refine ⟨_, out, events, replay, ran, steps, ⟨?_, ?_, ?_, ?_⟩, owned⟩
  · exact (register 10).trans ((congrArg (fun t : CPU => t.reg 10) executed).trans
      (effect.value.trans (congrArg (BitVec.ofNat 64) (check_number_upstream (publicInput s)))))
  · exact agree.pc.symm.trans ((congrArg CPU.pc executed).trans
      (effect.returnTo.trans (by rw [nextLink]; exact Crypto.Poly1305.RISCV64.align_link _ call.link)))
  · intro r member
    obtain ⟨h5, h6, h10, h11⟩ := saved_regs_other r member
    have kept : next.reg r = s.reg r := by
      by_cases zero : r = 0#5
      · subst r
        rfl
      · simp [next, afterCount, h11, zero]
    exact (register r).trans ((congrArg (fun t => t.reg r) executed).trans
      ((effect.preserved r h5 h6 h10 h11).trans kept))
  · intro p held
    exact (agree.memory p held).symm.trans ((congrArg (fun t : CPU => t.mem.cells p) executed).trans
      (congrArg (·.cells p) (effect.memory.trans nextMem)))

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => scope base call.cpu
  accesses events := events.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound call := 5 * inputCount call.cpu + 5
  scheduled := fun {base} call env events out =>
    ScheduledExecution instructions base env.schedule 0 call.cpu (invocationOps call.cpu) events out
  costed := fun {base} call env profile events out cost =>
    Costed base profile env.schedule 0 call.cpu (invocationOps call.cpu) events out cost
  samePublic a b := a.cpu.reg 1 = b.cpu.reg 1 ∧ a.cpu.reg 10 = b.cpu.reg 10 ∧
    a.cpu.reg 11 = b.cpu.reg 11 ∧ publicInput a.cpu = publicInput b.cpu

private theorem symbolicEqual : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => units) ?_
  · intro base call env
    obtain ⟨_, out, events, _, ran, bound, result, rights⟩ := run_call call env
    refine ⟨out, events, ran, bound, result, ?_⟩
    intro e present access hit
    obtain ⟨a, found, rfl⟩ := List.mem_map.mp hit
    exact rights e present a found
  · intro base a b envA envB same profile
    obtain ⟨_, outA, eventsA, replayA, runA, _, _, _⟩ := run_call a envA
    obtain ⟨_, outB, eventsB, replayB, runB, _, _, _⟩ := run_call b envB
    have trace : eventsA = eventsB := by
      rw [replayA.observations_eq, replayB.observations_eq]
      unfold invocationOps publicInput inputCount
      rw [pointer_observations, pointer_observations, a.pc, b.pc,
        same.2.1, same.2.2.1]
      have inputsEqual := same.2.2.2
      unfold publicInput inputCount at inputsEqual
      rw [same.2.1] at inputsEqual
      rw [inputsEqual]
    rw [← trace] at runB
    exact ⟨outA, outB, eventsA, _, costed runA profile, costed runB profile⟩
  · intro base call env profile events out cost run
    exact run.erase

structure SailEnvironment {base : Addr} (call : Invocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ChunkCodePlacement instructions base call.cpu.mem
  suffix : ∀ i : Fin fetchSuffix.size,
    call.cpu.mem.read8 (base + BitVec.ofNat 64 (Crypto.Keccak256.byteLength instructions + i.val)) =
      fetchSuffix[i].toBitVec
  ram : ∀ p, (scope base call.cpu).protected p → RAMWindow p 1

def sailTransfer : SailTransfer specification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path
    have checked (m : Machine) (idx : Nat) (profile : DecodeProfile m) (fits : idx < instructions.length) :
        ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk instructions m idx := by
      apply kzgcellindiceswrappedDecodeAtStarts m profile idx
      rw [← Option.some.inj kzgcellindiceswrappedDecodeStartsComplete]
      exact List.mem_range.mpr fits
    obtain ⟨_, _, _, _, serial, _, _, allowed⟩ := run_call call env.legacy
    have observed := ScheduledExecution.events_eq path serial
    have executable (tick : Nat) (s : CPU)
        (before : s.mem.canExec base (Crypto.Keccak256.byteLength instructions + 2) = true) :
        (env.legacy.schedule.advance tick s).canExec base (Crypto.Keccak256.byteLength instructions + 2) = true := by
      have cells (j : Nat) (fit : j < Crypto.Keccak256.byteLength instructions + 2) :=
        env.legacy.schedule.preserves tick s _ (code_held call j fit)
      exact (canExec_cells_eq _ _ _ _ cells).symm.trans before
    have facts := ScheduledExecution.placement path call.image env.placement
      (fun j fit => code_held call j (by omega)) executable (by
        intro e he a ha kind
        exact data_window_of_scope (allowed e (observed ▸ he) a ha) env.ram kind)
    obtain ⟨actual, run, final, sys⟩ := ScheduledExecution.to_sail path facts validDecoded checked env.board env.initial
    exact ⟨actual, run, final, sys⟩

namespace kzg_check_cell_indices

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal symbolicEqual (fun _ => units) (fun step => step.erase)

end kzg_check_cell_indices
end Crypto.KzgCellIndices.RISCV64
