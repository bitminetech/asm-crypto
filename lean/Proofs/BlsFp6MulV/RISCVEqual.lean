import Proofs.BlsFp6MulV.RISCVTrace
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFp6MulV.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement MemorySchedule memoryEvent)
open Crypto.AES128CTR.RISCV64 (observations_length)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions OwnedTiming PlacedSailTransfer frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.BlsFp6Neg (Coefficients fullRegion readFp6)
open Crypto.BlsFp12Conjugate (slice_inside readFp6_common readFp6_agree)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.RISCV64.SailPort

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

def codeRegion (s : CPU) (image : Image) : Region :=
  ⟨image.addr s, byteLength image.bytes + 2⟩

def scopeAt (s : CPU) : BorrowScope where
  shared p := (∃ image, (codeRegion s image).Contains p) ∨
    ((fullRegion (input s)).Contains p ∨ (table s).Contains p) ∧
      ¬(fullRegion (output s)).Contains p ∧ ¬(stack s).Contains p
  exclusive p := (fullRegion (output s)).Contains p ∨ (stack s).Contains p

def Aligned (r : Region) (n : Nat) : Prop := r.base.toNat % n = 0

def Readable (r : Region) (m : Crypto.RISCV64.Memory) : Prop :=
  ∀ p, r.Contains p → m.canRead p 1 = true

def Writable (r : Region) (m : Crypto.RISCV64.Memory) : Prop :=
  ∀ p, r.Contains p → m.canWrite p 1 = true

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  boundary : Boundary cpu
  placed : Placed cpu cpu
  codeExtent : ∀ r, (codeRegion cpu r).Valid
  separateResult : ∀ r, (fullRegion (output cpu)).Disjoint (codeRegion cpu r)
  separateStack : ∀ r, (stack cpu).Disjoint (codeRegion cpu r)
  leftAligned : Aligned (fullRegion (input cpu)) 8
  tableAligned : Aligned (table cpu) 8
  resultAligned : Aligned (fullRegion (output cpu)) 8
  stackAligned : Aligned (stack cpu) 16
  readableLeft : Readable (fullRegion (input cpu)) cpu.mem
  readableTable : Readable (table cpu) cpu.mem
  readableStack : Readable (stack cpu) cpu.mem
  writableResult : Writable (fullRegion (output cpu)) cpu.mem
  writableStack : Writable (stack cpu) cpu.mem
  permissions : ScopedPermissions (scopeAt cpu) cpu.mem

structure Invocation.Environment {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (scopeAt call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeAt call.cpu) (event tick state)

theorem Invocation.held {base : Addr} (c : Invocation base) : HoldsImage c.cpu (scopeAt c.cpu) := by
  constructor
  intro image i hi
  exact .inl (.inl ⟨image, caller_region_contains_offset _ (c.codeExtent image) _ hi⟩)

private theorem read_grant {m : Crypto.RISCV64.Memory} {r : Region} (valid : r.Valid)
    (reading : Readable r m) (aligned : Aligned r 8) : ReadWindow r m := by
  intro off offsetAligned fits
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_read _ _ valid reading off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold Aligned at aligned
  omega

private theorem write_grant {m : Crypto.RISCV64.Memory} {r : Region} (valid : r.Valid)
    (writing : Writable r m) (aligned : Aligned r 8) : WriteWindow r m := by
  intro off offsetAligned fits
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_write _ _ valid writing off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold Aligned at aligned
  omega

theorem Invocation.access {base : Addr} (c : Invocation base) : Permissions c.cpu c.cpu := by
  have aligned := c.stackAligned
  have stack8 : Aligned (stack c.cpu) 8 := by
    unfold Aligned at aligned ⊢
    omega
  exact ⟨read_grant c.boundary.sourceValid c.readableLeft c.leftAligned,
    write_grant c.boundary.resultValid c.writableResult c.resultAligned,
    read_grant c.boundary.tableValid c.readableTable c.tableAligned,
    read_grant c.boundary.stackValid c.readableStack stack8,
    write_grant c.boundary.stackValid c.writableStack stack8⟩

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : (readFp6 out.mem (output c.cpu)).values = reference (readFp6 c.cpu.mem (input c.cpu)).bytes
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  frame : ∀ p, (scopeAt c.cpu).protected p → ¬(scopeAt c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem result_of {base : Addr} (c : Invocation base) {out : CPU}
    (agree : BorrowAgreement (scopeAt c.cpu).protected (complete c.cpu) out) (executed : Run c.cpu) : Result c out := by
  have words : readFp6 out.mem (output c.cpu) = readFp6 (complete c.cpu).mem (output c.cpu) := by
    rw [readFp6_common, readFp6_common]
    exact readFp6_agree _ _ _ c.boundary.resultValid (fun addr hit => (agree.memory addr (.inr (.inl hit))).symm)
  have value : (readFp6 (complete c.cpu).mem (output c.cpu)).values = reference (readFp6 c.cpu.mem (input c.cpu)).bytes := by
    rw [executed.abi.memory, rotated_words c.cpu c.boundary executed.child executed.rotation]
    exact coefficients_reference _ c.boundary.canonical
  have registers (r : Reg) : out.reg r = (complete c.cpu).reg r := by simp only [CPU.reg, agree.registers]
  refine ⟨(congrArg Coefficients.values words).trans value, agree.pc.symm.trans executed.abi.returns,
    (registers _).trans executed.abi.stack, fun i => (registers _).trans (executed.abi.saved i), ?_⟩
  intro addr held excluded
  apply (agree.memory addr held).symm.trans
  rw [executed.abi.memory, executed.rotation.memory]
  have b := c.boundary
  have noStack : ¬(stack c.cpu).Contains addr := fun h => excluded (.inr h)
  have noOutput : ¬(fullRegion (output c.cpu)).Contains addr := fun h => excluded (.inl h)
  refine (rotation_outside _ _ _ _ addr b.resultValid noOutput).trans ((executed.child.outside addr ?_ ?_).trans ?_)
  · exact fun h => noStack (slice_inside _ 0 160 b.stackValid (by change 0+160 ≤ 368; decide) (by decide) _ h)
  · exact fun h => noStack (slice_inside _ 160 96 b.stackValid (by change 160+96 ≤ 368; decide) (by decide) _ h)
  · exact kept_frame _ b addr (fun h => noStack (slice_inside _ 256 112 b.stackValid
      (by change 256+112 ≤ 368; decide) (by decide) _ h))

private theorem complete_call {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out, Run c.cpu ∧ ScheduledPath c.cpu env.schedule 0 c.cpu (observation c.cpu) out ∧ Result c out ∧
      ∀ e ∈ observation c.cpu, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a) := by
  have executed := run c.cpu c.boundary c.placed c.access
  have rights := executed.path.borrowed_accesses c.permissions
  obtain ⟨out, scheduled, agree⟩ :=
    executed.path.scheduled env.schedule 0 c.placed c.held (BorrowAgreement.refl _ _) rights
  exact ⟨out, executed, scheduled, result_of c agree executed, rights⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {_base} c => scopeAt c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 562
  scheduled := fun {_base} c env events out => ScheduledPath c.cpu env.schedule 0 c.cpu events out
  costed := fun {_base} c env _ events out cost =>
    ScheduledPath c.cpu env.schedule 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

private theorem recorded {base : Addr} (c : Invocation base) {events : List (List Access)}
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a)) :
    ∀ e ∈ events, ∀ access ∈ e.map memoryEvent, CallAccess (scopeAt c.cpu) access := by
  intro e he access ha
  obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
  exact rights e he a member

private theorem loop_count (s : CPU) (n : Nat) : (loopObservations s n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [loopObservations, List.length_append, observations_length, ih, Nat.mul_succ]
    rfl

set_option maxRecDepth 20000 in
private theorem observation_count (s : CPU) : (observation s).length = 562 := by
  have inner_loop (u : CPU) (n : Nat) : (Crypto.BlsFp2MulNr.RISCV64.loopObservations u n).length = 6*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Crypto.BlsFp2MulNr.RISCV64.loopObservations, List.length_append, observations_length, ih, Nat.mul_succ]
      rfl
  simp only [observation, Phase.events, Crypto.BlsFp2MulNr.RISCV64.observation, inner_loop, loop_count,
    List.length_append, observations_length]
  decide +kernel

private theorem complete_execution : specification.Complete := by
  intro base c env
  obtain ⟨out, _, path, result, rights⟩ := complete_call c env
  refine ⟨out, observation c.cpu, path, ?_, result, recorded c rights⟩
  change (observation c.cpu).length ≤ 562
  rw [observation_count]

private theorem timing : OwnedTiming specification := by
  intro base a b envA envB same _
  obtain ⟨outA, runA, pathA, _, allowedA⟩ := complete_call a envA
  obtain ⟨outB, runB, pathB, _, allowedB⟩ := complete_call b envB
  have agree := public_trace a.boundary b.boundary same runA runB
  rw [← agree] at pathB allowedB
  exact ⟨outA, outB, observation a.cpu, _, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩,
    recorded a allowedA, recorded b allowedB⟩

structure SailEnvironment {base : Addr} (c : Invocation base) where
  legacy : c.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : SailPlacement c.cpu (scopeAt c.cpu)

def sailTransfer : PlacedSailTransfer specification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    SailRun env.legacy.schedule 0 env.machine call.cpu events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path owned
    exact path.to_sail env.placement
      (fun e he a ha => owned e he (memoryEvent a) (List.mem_map_of_mem ha)) env.board env.initial

namespace bls_fp6_mul_v

def requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete_execution timing (fun _ => ()) (fun h => h.1)

#print axioms equal
end bls_fp6_mul_v
end Crypto.BlsFp6MulV.RISCV64
