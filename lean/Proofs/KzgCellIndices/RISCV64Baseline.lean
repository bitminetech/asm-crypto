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
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope SailTransfer)
open Crypto.Poly1305.RISCV64 (Op Replay ScheduledExecution CodeGrants execute loaded PublicFlow
  decodeChunk)

def codeRegion (base : Addr) : Region := ⟨base, 30⟩

def inputCount (s : CPU) : Nat := (s.reg 11).toNat

private theorem countValue (s : CPU) :
    s.reg 11 = BitVec.ofNat 64 (inputCount s) := by
  apply BitVec.eq_of_toNat_eq
  unfold inputCount
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (s.reg 11).isLt]

def publicInput (s : CPU) : List IndexBytes :=
  inputs s.mem.read64 (s.reg 10) (inputCount s)

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (indicesRegion (s.reg 10) (inputCount s)).Contains p
  exclusive _ := False

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  codeValid : (codeRegion base).Valid
  image : loaded instructions base cpu
  executable : CodeGrants instructions base cpu
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  link : (cpu.reg 1).toNat % 2 = 0
  extent : (indicesRegion (cpu.reg 10) (inputCount cpu)).Valid
  aligned : inputCount cpu ≠ 0 → (cpu.reg 10).toNat % 8 = 0
  inputReadable : ∀ p, (indicesRegion (cpu.reg 10) (inputCount cpu)).Contains p → cpu.mem.canRead p 1 = true
  rights : ScopedPermissions (scope base cpu) cpu.mem

structure Invocation.Environment {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (scope base call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (scope base call.cpu) (event tick s)

def savedRegs : List Reg :=
  [2#5, 3#5, 4#5, 8#5, 9#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5]

structure Result {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  value : out.reg 10 = BitVec.ofNat 64 (check (publicInput call.cpu)).number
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

private theorem image_bytes : Crypto.Keccak256.byteLength instructions = 28 := by decide +kernel

private theorem code_held {base : Addr} (call : Invocation base) (j : Nat)
    (fits : j < Crypto.Keccak256.byteLength instructions + 2) :
    (scope base call.cpu).protected (base + BitVec.ofNat 64 j) :=
  .inl (.inl (caller_region_contains_offset _ call.codeValid j (by simpa only [codeRegion, image_bytes] using fits)))

def invocationOps (s : CPU) : List Op := (invocationCode (publicInput s)).map wrap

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

theorem run_call {base : Addr} (call : Invocation base) (env : call.Environment) :
    ∃ serial out events, Replay instructions base call.cpu (invocationOps call.cpu) events serial ∧
      ScheduledExecution instructions base env.schedule 0 call.cpu (invocationOps call.cpu) events out ∧
      events.length ≤ 5 * inputCount call.cpu + 4 ∧ Result call out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base call.cpu) (memoryEvent a) := by
  let s := call.cpu
  have count : s.reg 11 = BitVec.ofNat 64 (inputCount s) := countValue s
  obtain ⟨events, replay⟩ := native s (inputCount s) call.pc (s.reg 11).isLt count call.image
    call.executable (all_reads call)
  have effect := native_outcome s (inputCount s) (s.reg 11).isLt count
  have owned := replay.borrowed_accesses call.rights
  obtain ⟨out, ran, agree⟩ := replay.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (owned e he a ha))
    (fun j fit => code_held call j (by omega))
  have register (r : Reg) : out.reg r = (run (invocationCode (publicInput s)) s).reg r := by
    unfold CPU.reg publicInput
    rw [agree.registers]
  have steps : events.length ≤ 5 * inputCount s + 4 := by
    rw [replay.event_count, List.length_map]
    simpa only [publicInput, inputs_length] using invocation_bound (publicInput s)
  refine ⟨_, out, events, replay, ran, steps, ⟨?_, ?_, ?_, ?_⟩, owned⟩
  · exact (register 10).trans effect.value
  · exact agree.pc.symm.trans (effect.returnTo.trans (Crypto.Poly1305.RISCV64.align_link _ call.link))
  · intro r member
    obtain ⟨h5, h6, h10, h11⟩ := saved_regs_other r member
    exact (register r).trans (effect.preserved r h5 h6 h10 h11)
  · intro p held
    exact (agree.memory p held).symm.trans (congrArg (·.cells p) effect.memory)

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
  stepBound call := 5 * inputCount call.cpu + 4
  scheduled := fun {base} call env events out =>
    ScheduledExecution instructions base env.schedule 0 call.cpu (invocationOps call.cpu) events out
  costed := fun {base} call env profile events out cost =>
    Costed base profile env.schedule 0 call.cpu (invocationOps call.cpu) events out cost
  samePublic a b := a.cpu.reg 1 = b.cpu.reg 1 ∧ a.cpu.reg 10 = b.cpu.reg 10 ∧
    inputCount a.cpu = inputCount b.cpu ∧ publicInput a.cpu = publicInput b.cpu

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
      unfold invocationOps publicInput
      rw [invocation_observations a.cpu (inputCount a.cpu) (a.cpu.reg 11).isLt (countValue a.cpu),
        invocation_observations b.cpu (inputCount b.cpu) (b.cpu.reg 11).isLt (countValue b.cpu),
        a.pc, b.pc]
      change invocationTrace base (a.cpu.reg 10) (publicInput a.cpu) =
        invocationTrace base (b.cpu.reg 10) (publicInput b.cpu)
      rw [same.2.1, show publicInput a.cpu = publicInput b.cpu from same.2.2.2]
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
