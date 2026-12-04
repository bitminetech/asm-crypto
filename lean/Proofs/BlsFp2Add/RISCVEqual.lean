import Proofs.BlsFp2Add.RISCVSchedule
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFp2Add.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement MemorySchedule memoryEvent)
open Crypto.AES128CTR.RISCV64 (observations_length)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions OwnedTiming PlacedSailTransfer frameSlot)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord writeWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFp2Add.ARM64 (lowOutside original_words words_from_read)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.RISCV64.SailPort

def codeRegion (s : CPU) (image : Image) : Region :=
  ⟨image.addr s, byteLength image.bytes + 2⟩

def scopeAt (s : CPU) : BorrowScope where
  shared p := (∃ image, (codeRegion s image).Contains p) ∨
    ((left s).Contains p ∨ (right s).Contains p ∨ (constants s).Contains p) ∧
      ¬(destination s).Contains p ∧ ¬(stack s).Contains p
  exclusive p := (destination s).Contains p ∨ (stack s).Contains p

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
  separateResult : ∀ r, (destination cpu).Disjoint (codeRegion cpu r)
  separateStack : ∀ r, (stack cpu).Disjoint (codeRegion cpu r)
  leftAligned : Aligned (left cpu) 8
  rightAligned : Aligned (right cpu) 8
  tableAligned : Aligned (constants cpu) 8
  resultAligned : Aligned (destination cpu) 8
  stackAligned : Aligned (stack cpu) 16
  readableLeft : Readable (left cpu) cpu.mem
  readableRight : Readable (right cpu) cpu.mem
  readableTable : Readable (constants cpu) cpu.mem
  readableStack : Readable (stack cpu) cpu.mem
  writableResult : Writable (destination cpu) cpu.mem
  writableStack : Writable (stack cpu) cpu.mem
  permissions : ScopedPermissions (scopeAt cpu) cpu.mem

structure Invocation.Environment {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (scopeAt call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeAt call.cpu) (event tick state)

private theorem Invocation.held {base : Addr} (c : Invocation base) : HoldsImage c.cpu (scopeAt c.cpu) := by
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

private theorem Invocation.access {base : Addr} (c : Invocation base) : Permissions c.cpu c.cpu := by
  have aligned := c.stackAligned
  have stack8 : Aligned (stack c.cpu) 8 := by
    unfold Aligned at aligned ⊢
    omega
  exact ⟨read_grant c.boundary.leftValid c.readableLeft c.leftAligned,
    read_grant c.boundary.rightValid c.readableRight c.rightAligned,
    read_grant c.boundary.tableValid c.readableTable c.tableAligned,
    write_grant c.boundary.dstValid c.writableResult c.resultAligned,
    read_grant c.boundary.stackValid c.readableStack stack8,
    write_grant c.boundary.stackValid c.writableStack stack8⟩

private def expected (s : CPU) : Nat × Nat :=
  reference (readCoefficients s.mem (left s).base).bytes (readCoefficients s.mem (right s).base).bytes

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  fieldValue : (readCoefficients out.mem (destination c.cpu).base).values = expected c.cpu
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  frame : ∀ p, (scopeAt c.cpu).protected p → ¬(destination c.cpu).Contains p → ¬(Crypto.BlsFp2Add.RISCV64.stack c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem serial_words (s : CPU) :
    readCoefficients (resultMemory s) (destination s).base = carried s := by
  let mem := resultMemory s
  let p := (destination s).base
  have lo : readWords mem p = (carried s).c0 := by
    have unchanged : readWords mem p = readWords (firstMemory s) p :=
      original_words (firstMemory s) (p + 48#64) p (carried s).c1 (lowOutside p)
    rw [unchanged]
    apply words_from_read
    intro i
    exact writeWords_word (reservedMemory s) p (nthWord (carried s).c0) 6 i.val i.isLt (by decide)
  have hi : readWords mem (p + 48#64) = (carried s).c1 := by
    apply words_from_read
    intro i
    exact writeWords_word (firstMemory s) (p + 48#64) (nthWord (carried s).c1) 6 i.val i.isLt (by decide)
  have h0 : readLimbs mem p = (carried s).c0 := lo
  have h1 : readLimbs mem (p + 48#64) = (carried s).c1 := hi
  generalize carried s = values at h0 h1 ⊢
  cases values
  simp [readCoefficients] at h0 h1 ⊢
  exact ⟨h0, h1⟩

private theorem read_agreement {base : Addr} (c : Invocation base) {final out : CPU}
    (agreement : BorrowAgreement (scopeAt c.cpu).protected final out) :
    readCoefficients out.mem (destination c.cpu).base = readCoefficients final.mem (destination c.cpu).base := by
  let p := (destination c.cpu).base
  have component (offset : Nat) (fits : offset + 48 ≤ 96) :
      readWords out.mem (p + BitVec.ofNat 64 offset) = readWords final.mem (p + BitVec.ofNat 64 offset) := by
    apply words_from_read
    intro i
    have sameWord :
        out.mem.read64 (p + BitVec.ofNat 64 offset + BitVec.ofNat 64 (8 * i.val)) =
          final.mem.read64 (p + BitVec.ofNat 64 offset + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      apply (agreement.memory _ ?_).symm
      apply Or.inr
      apply Or.inl
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      apply caller_region_contains_offset _ c.boundary.dstValid
      change offset + (8 * i.val + j.val) < 96
      have iFit := i.isLt
      have jFit := j.isLt
      omega
    rw [sameWord]
    fin_cases i <;> simp [readWords, nthWord, BitVec.add_zero]
  have h0 := component 0 (by decide)
  have h1 := component 48 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  change Coefficients.mk (readWords out.mem p) (readWords out.mem (p + 48#64)) = _
  rw [h0, h1]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem result_of {base : Addr} (c : Invocation base) {final out : CPU}
    (agreement : BorrowAgreement (scopeAt c.cpu).protected final out) (serial : Outcome c.cpu final) :
    Result c out := by
  have words := read_agreement c agreement
  rw [serial.memory, serial_words] at words
  have reg (r : Reg) : out.reg r = final.reg r := by simp only [CPU.reg, agreement.registers]
  refine ⟨(congrArg Coefficients.values words).trans
    (coefficients_reference _ _ c.boundary.canonicalLeft c.boundary.canonicalRight),
    agreement.pc.symm.trans serial.pc, (reg _).trans serial.stack, fun i => (reg _).trans (serial.restored i), ?_⟩
  intro p held dst stk
  refine (agreement.memory p held).symm.trans ?_
  rw [serial.memory]
  have outputOutside : 96 ≤ (p - (destination c.cpu).base).toNat :=
    caller_outside_delta _ c.boundary.dstValid p dst
  have stackOutside : 112 ≤ (p - (stack c.cpu).base).toNat :=
    caller_outside_delta _ c.boundary.stackValid p stk
  calc
    _ = (firstMemory c.cpu).cells p :=
      writeWords_outside (firstMemory c.cpu) ((destination c.cpu).base + 48#64)
        (nthWord (carried c.cpu).c1) 6 p (high_distance outputOutside)
    _ = (reservedMemory c.cpu).cells p :=
      writeWords_outside (reservedMemory c.cpu) (destination c.cpu).base
        (nthWord (carried c.cpu).c0) 6 p (Nat.le_trans (by decide : 48 ≤ 96) outputOutside)
    _ = _ :=
      writeWords_outside c.cpu.mem (stack c.cpu).base (fun i => c.cpu.reg (frameSlot i).register)
        13 p (Nat.le_trans (by decide : 104 ≤ 112) stackOutside)

set_option maxRecDepth 8192 in
private theorem complete_call {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out, ScheduledPath c.cpu env.schedule 0 c.cpu (observation c.cpu) out ∧ Result c out ∧
      ∀ e ∈ observation c.cpu, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a) := by
  have path := run c.boundary c.placed c.access
  have rights := path.borrowed_accesses c.permissions
  obtain ⟨out, schedule, agreement⟩ := path.scheduled env.schedule 0 c.placed c.held (BorrowAgreement.refl _ _) rights
  exact ⟨out, schedule, result_of c agreement (serial c.cpu c.boundary), rights⟩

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
  stepBound := fun _ => 298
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

private theorem observation_count (s : CPU) : (observation s).length = 298 := by
  simp only [observation, List.length_append, observations_length]
  decide +kernel

private theorem complete : specification.Complete := by
  intro base c env
  obtain ⟨out, path, result, rights⟩ := complete_call c env
  refine ⟨out, observation c.cpu, path, ?_, result, recorded c rights⟩
  change (observation c.cpu).length ≤ 298
  rw [observation_count]

private theorem timing : OwnedTiming specification := by
  intro base a b envA envB same _
  obtain ⟨outA, pathA, _, allowedA⟩ := complete_call a envA
  obtain ⟨outB, pathB, _, allowedB⟩ := complete_call b envB
  have agree := public_trace a.boundary b.boundary same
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

namespace bls_fp2_add

def requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete timing (fun _ => ()) (fun h => h.1)

#print axioms equal
end bls_fp2_add
end Crypto.BlsFp2Add.RISCV64
