import Reference.X25519MulStandard
import Proofs.X25519MulStandard.RISCV64Public
import Proofs.Ed25519FeMul.RISCV64AmbientReplay
import Proofs.BorrowedState
import Proofs.RISCV64.Generated.SailX25519MulStandardDecode
import Proofs.X25519Add.Borrow
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.HMACSHA256.BorrowedNative
import Proofs.HMACSHA256.RISCV64Frame

namespace Crypto.X25519.Mul.Standard.RISCV64


open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read restricted_write restricted_exec restricted_scope)
open Crypto.Baseline
open Crypto.X25519.Add (Word Words Words.bytes fieldRegion scope fixed_protected)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write
  allPerm_true_iff)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions PlacedSailTransfer OwnedTiming within_scope aligned_link)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded Replay ScheduledExecution Op decodeChunk)
open Crypto.Keccak256 (byteLength)

def codeRegion (base : Addr) : Region := ⟨base, 662⟩
def resultAddr (s : CPU) := s.reg 12#5
def leftAddr (s : CPU) := s.reg 10#5
def rightAddr (s : CPU) := s.reg 11#5
def scratchRegion (s : CPU) : Region := ⟨stackBase s, 64⟩
def callScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨
    (((fieldRegion (leftAddr s)).Contains p ∨ (fieldRegion (rightAddr s)).Contains p) ∧
      ¬(fieldRegion (resultAddr s)).Contains p)
  exclusive p := (fieldRegion (resultAddr s)).Contains p ∨ (scratchRegion s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  code : loaded instructions base cpu
  baseAligned : base.toNat % 8 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  resultAligned : (resultAddr cpu).toNat % 8 = 0
  leftAligned : (leftAddr cpu).toNat % 8 = 0
  rightAligned : (rightAddr cpu).toNat % 8 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  codeExtent : (codeRegion base).Valid
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  leftExtent : (fieldRegion (leftAddr cpu)).Valid
  rightExtent : (fieldRegion (rightAddr cpu)).Valid
  scratchExtent : (scratchRegion cpu).Valid
  scratchLeft : (scratchRegion cpu).Disjoint (fieldRegion (leftAddr cpu))
  scratchRight : (scratchRegion cpu).Disjoint (fieldRegion (rightAddr cpu))
  leftDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (leftAddr cpu))
  rightDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (rightAddr cpu))
  scratchOutput : (scratchRegion cpu).Disjoint (fieldRegion (resultAddr cpu))
  scratchCode : (scratchRegion cpu).Disjoint (codeRegion base)
  separateCode : (fieldRegion (resultAddr cpu)).Disjoint (codeRegion base)
  executable : cpu.mem.canExec base 662 = true
  writable : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true
  leftReadable : ∀ p, (fieldRegion (leftAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  rightReadable : ∀ p, (fieldRegion (rightAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  scratchReadable : ∀ p, (scratchRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  scratchWritable : ∀ p, (scratchRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
private noncomputable def Invocation.clipped {base : Addr} (c : Invocation base) : Invocation base := by
  let sc := callScope base c.cpu
  refine { c with
    cpu := view sc c.cpu
    code := by simpa [loaded, view_mem] using c.code
    executable := ?_
    writable := ?_
    leftReadable := ?_
    rightReadable := ?_
    scratchReadable := ?_
    scratchWritable := ?_ }
  · rw [view_mem, restricted_exec (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      exact .inl (.inl (caller_region_contains_offset _ c.codeExtent _ hi)))]
    exact c.executable
  · intro p hp
    rw [view_mem, restricted_write (scope := sc) (m := c.cpu.mem) (by
      intro i hi; have : i = 0 := by omega
      subst i; simpa using (show sc.exclusive p from .inl hp))]
    exact c.writable p hp
  · intro p hp
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi; have : i = 0 := by omega
      subst i
      simpa using (show sc.protected p from
        .inl (.inr ⟨.inl hp, fun h => c.leftDisjoint p ⟨h, hp⟩⟩)))]
    exact c.leftReadable p hp
  · intro p hp
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi; have : i = 0 := by omega
      subst i
      simpa using (show sc.protected p from
        .inl (.inr ⟨.inr hp, fun h => c.rightDisjoint p ⟨h, hp⟩⟩)))]
    exact c.rightReadable p hp
  · intro p hp
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi; have : i = 0 := by omega
      subst i; simpa using (show sc.protected p from .inr (.inr hp)))]
    exact c.scratchReadable p hp
  · intro p hp
    rw [view_mem, restricted_write (scope := sc) (m := c.cpu.mem) (by
      intro i hi; have : i = 0 := by omega
      subst i; simpa using (show sc.exclusive p from .inr hp))]
    exact c.scratchWritable p hp

private theorem Invocation.clippedRights {base : Addr} (c : Invocation base) :
    ScopedPermissions (callScope base c.cpu) c.clipped.cpu.mem := restricted_scope _ _

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (callScope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (callScope base c.cpu) (event tick state)

private theorem Invocation.codeRights {base : Addr} (c : Invocation base) :
    CodeGrants instructions base c.cpu := by
  have length : byteLength instructions = 660 := by decide +kernel
  have aligned := c.baseAligned
  refine ⟨by omega, ?_⟩
  rw [length]
  exact (allPerm_true_iff _ _ _ _).mpr (fun i hi =>
    (allPerm_true_iff _ _ _ _).mp c.executable i (by omega))

private theorem aligned_scratch (s : CPU) (aligned : (s.reg 2#5).toNat % 16 = 0) :
    (stackBase s).toNat % 8 = 0 := by
  change ((s.reg 2#5) - 64#64).toNat % 8 = 0
  rw [BitVec.toNat_sub]
  change (2 ^ 64 - 64 + (s.reg 2#5).toNat) % 2 ^ 64 % 8 = 0
  have bound := (s.reg 2#5).isLt
  omega

private theorem Invocation.grants {base : Addr} (c : Invocation base) : Grants c.cpu := by
  have left : c.cpu.mem.canRead (leftAddr c.cpu) 32 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ c.leftExtent c.leftReadable 0 32 (by change 0 + 32 ≤ 32; decide)
  have right : c.cpu.mem.canRead (rightAddr c.cpu) 32 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ c.rightExtent c.rightReadable 0 32 (by change 0 + 32 ≤ 32; decide)
  have result : c.cpu.mem.canWrite (resultAddr c.cpu) 32 = true := by
    simpa only [BitVec.add_zero] using caller_region_write _ _ c.resultExtent c.writable 0 32 (by change 0 + 32 ≤ 32; decide)
  have stackRead : c.cpu.mem.canRead (stackBase c.cpu) 64 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ c.scratchExtent c.scratchReadable 0 64 (by change 0 + 64 ≤ 64; decide)
  have stackWrite : c.cpu.mem.canWrite (stackBase c.cpu) 64 = true := by
    simpa only [BitVec.add_zero] using caller_region_write _ _ c.scratchExtent c.scratchWritable 0 64 (by change 0 + 64 ≤ 64; decide)
  exact ⟨⟨c.leftAligned,left⟩,⟨c.rightAligned,right⟩,aligned_scratch _ c.stackAligned,
    stackRead,stackWrite,⟨c.resultAligned,result⟩⟩

private theorem Invocation.codeHeld {base : Addr} (c : Invocation base) (i : Nat) (within : i < 662) :
    (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) :=
  Or.inl (Or.inl (caller_region_contains_offset _ c.codeExtent _ within))

private theorem resultByteHeld {base : Addr} (c : Invocation base) (i : Fin 4) (j : Fin 8) :
    (callScope base c.cpu).protected
      (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  apply Or.inl
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.resultExtent _ (by
    change 8 * i.val + j.val < 32
    have := i.isLt
    have := j.isLt
    omega)

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  exactWords : memoryWords out (resultAddr c.cpu) = answer c.cpu
  fieldValue : Crypto.X25519.Mul.Standard.fieldValue (memoryWords out (resultAddr c.cpu)).bytes =
    Crypto.X25519.Mul.Standard.fieldValue (inputA c.cpu).bytes * Crypto.X25519.Mul.Standard.fieldValue (inputB c.cpu).bytes
  returnPc : out.pc = c.cpu.reg 1#5
  success : out.reg 10#5 = 0
  saved : ∀ r ∉ localClobbers, out.reg r = c.cpu.reg r
  outside : ∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    ¬(scratchRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  permissions : ∀ p, (callScope base c.cpu).protected p → out.mem.perm p = c.cpu.mem.perm p

private theorem native_permissions {bytes : List (Array UInt8)} {base : Addr} {P : Addr → Prop}
    {env : MemorySchedule P} {tick start ops trace out} (run : ScheduledExecution bytes base env tick start ops trace out) :
    ∀ p, P p → out.mem.perm p = start.mem.perm p := by
  induction run with
  | nil => exact fun _ _ => rfl
  | @step tick s out op ops trace fetched granted tail ih =>
    intro p held
    have keeps := env.preserves tick s p held
    exact (ih p held).trans ((op.permissions (s.write (env.advance tick s)) p).trans
      (by
        change (env.advance tick s).perm p = s.mem.perm p
        simp only [Arm64.Memory.perm, keeps]))

private theorem replay_execution {bytes base s out code events}
    (path : Replay bytes base s code events out) : out = Crypto.Poly1305.RISCV64.execute code s := by
  induction path with
  | nil => rfl
  | step _ _ _ ih => exact ih

def run (s : CPU) := Crypto.Poly1305.RISCV64.execute program s

attribute [local irreducible] run

set_option maxRecDepth 16384 in
private theorem scheduleSerial {base : Addr} (c : Invocation base) (env : c.Environment)
    {serialState : CPU} {events : List (List Access)}
    (checked : Replay instructions base c.cpu program events serialState)
    (effect : SerialResult c.cpu serialState)
    (regs : ∀ r ∉ localClobbers, serialState.reg r = c.cpu.reg r)
    (accesses : ∀ e ∈ events, ∀ access ∈ e, CallAccess (callScope base c.cpu) (memoryEvent access)) :
    ∃ out, ScheduledExecution instructions base env.schedule 0 c.cpu program events out ∧
      events.length ≤ 232 ∧ Result c out ∧
      ∀ e ∈ events, ∀ access ∈ e, CallAccess (callScope base c.cpu) (memoryEvent access) := by
  have code (i : Nat) (inside : i < byteLength instructions) :
      (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) := by
    have length : byteLength instructions = 660 := by decide +kernel
    exact c.codeHeld i (by omega)
  obtain ⟨out, ran, agreement⟩ := checked.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he access ha => within_scope (accesses e he access ha)) code
  obtain ⟨memory, stack, returns, success⟩ := effect
  have reg (r : Reg) : out.reg r = serialState.reg r := by simp [CPU.reg, agreement.registers]
  have word (i : Fin 4) : out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (answer c.cpu) i.val := by
    have same : out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        serialState.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) :=
      read64_eq_of_cells _ (fun j => (agreement.memory _ (resultByteHeld c i j)).symm)
    rw [same, memory]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have result : memoryWords out (resultAddr c.cpu) = answer c.cpu := by
    have h0 := word 0
    have h1 := word 1
    have h2 := word 2
    have h3 := word 3
    generalize answer c.cpu = w at h0 h1 h2 h3 ⊢
    cases w
    simp [memoryWords, nthWord] at h0 h1 h2 h3 ⊢
    exact ⟨h0, h1, h2, h3⟩
  refine ⟨out, ran, by rw [checked.event_count]; decide +kernel,
    ⟨result, by rw [result]; exact (representsProduct_iff_fieldValue _ _ _).mp (answer_reference c.cpu), agreement.pc.symm.trans (returns.trans (aligned_link _ c.returnAligned)),
      (reg 10).trans success, fun r keep => (reg r).trans (regs r keep), ?_, native_permissions ran⟩, accesses⟩
  intro p held outside outsideStack
  refine (agreement.memory p held).symm.trans ?_
  rw [memory, stackImage]
  exact (writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.resultExtent _ outside)).trans
    (writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.scratchExtent _ outsideStack))

set_option maxRecDepth 16384 in
private theorem scheduledMul {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay instructions base c.cpu program events (run c.cpu) ∧
      ScheduledExecution instructions base env.schedule 0 c.cpu program events out ∧
      events.length ≤ 232 ∧ Result c out ∧
      ∀ e ∈ events, ∀ access ∈ e, CallAccess (callScope base c.cpu) (memoryEvent access) := by
  let small := c.clipped
  obtain ⟨events, narrow⟩ := native_trace small.cpu small.pc small.code small.codeRights small.grants
  have owned := narrow.borrowed_accesses c.clippedRights
  obtain ⟨lifted, native, _, _⟩ := Crypto.Ed25519.FeMul.RISCV64.restore_replay narrow c.cpu rfl
  rw [replay_execution native] at native
  have path : Replay instructions base c.cpu program events (run c.cpu) := by simpa only [run] using native
  have effect : SerialResult c.cpu (run c.cpu) := by simpa only [run] using serial_effect c.cpu
  have regs (r : Reg) (keep : r ∉ localClobbers) : (run c.cpu).reg r = c.cpu.reg r := by
    simpa only [run] using native_registers c.cpu r keep
  obtain ⟨out, scheduled, bound, result, access⟩ := scheduleSerial c env path effect regs owned
  exact ⟨out, events, path, scheduled, bound, result, access⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => callScope base c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 232
  scheduled := fun {base} c env events out => ScheduledExecution instructions base env.schedule 0 c.cpu program events out
  costed := fun {base} c env weight events out cost =>
    ScheduledExecution instructions base env.schedule 0 c.cpu program events out ∧ cost = (events.map weight).sum
  samePublic a b := SamePublic a.cpu b.cpu



private theorem complete : specification.Complete := by
  intro base call env
  obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduledMul call env
  refine ⟨out, _, native, bound, result, ?_⟩
  intro e he access ha
  obtain ⟨access, here, rfl⟩ := List.mem_map.mp ha
  exact allowed e he access here

private theorem timing : OwnedTiming specification := by
  intro base a b envA envB same weight
  obtain ⟨outA, eventsA, runA, scheduledA, _, _, ownedA⟩ := scheduledMul a envA
  obtain ⟨outB, eventsB, runB, scheduledB, _, _, ownedB⟩ := scheduledMul b envB
  have trace := public_trace runA runB same
  rw [← trace] at scheduledB ownedB
  refine ⟨outA, outB, eventsA, (eventsA.map weight).sum,
    ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩, ?_, ?_⟩
  · intro e he a ha
    obtain ⟨a, hit, rfl⟩ := List.mem_map.mp ha
    exact ownedA e he a hit
  · intro e he a ha
    obtain ⟨a, hit, rfl⟩ := List.mem_map.mp ha
    exact ownedB e he a hit

structure SailEnvironment {base : Addr} (call : Invocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ChunkCodePlacement instructions base call.cpu.mem
  suffix : call.cpu.mem.read16 (base + 660#64) = returnFetchSuffix
  ram : ∀ p, (callScope base call.cpu).protected p → RAMWindow p 1

set_option maxRecDepth 8192 in
def sailTransfer : PlacedSailTransfer specification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out native allowed
    have certify (m : Machine) (i : Nat) (profile : DecodeProfile m) (inside : i < instructions.length) :
        ChunkImageDecodeAt polyInstruction decodeChunk instructions m i :=
      x25519MulStandardDecode m i profile inside
    have valid : (instructions.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel
    have size : byteLength instructions = 660 := by decide +kernel
    have executable (tick : Nat) (s : CPU) (before : s.mem.canExec base (byteLength instructions + 2) = true) :
        (env.legacy.schedule.advance tick s).canExec base (byteLength instructions + 2) = true := by
      unfold Arm64.Memory.canExec at before ⊢
      rw [allPerm_true_iff] at before ⊢
      intro i hi
      have held := call.codeHeld i (by omega)
      unfold Arm64.Memory.perm at before ⊢
      have cell := env.legacy.schedule.preserves tick s _ held
      change s.mem.cells _ = (env.legacy.schedule.advance tick s).cells _ at cell
      rw [← cell]
      exact before i hi
    have facts := ScheduledExecution.placement native call.code env.placement (by
      intro i hi
      have length : byteLength instructions = 660 := by decide +kernel
      exact call.codeHeld i (by omega)) executable (by
      intro e he access ha kind
      exact data_window_of_scope (allowed e he (memoryEvent access) (List.mem_map.mpr ⟨access, ha, rfl⟩)) env.ram kind)
    exact ScheduledExecution.to_sail native facts valid certify env.board env.initial

namespace x25519_mul

def requirements : BorrowedState.Requirements :=
  ⟨sailTransfer.specification, fun out => out.1.reg 10#5, fun _ => 0⟩

theorem equal : BorrowedState.Equal requirements :=
  ⟨sailTransfer.equal complete timing (fun _ _ => 1) (fun run => run.1),
    fun _ _ r => r.success⟩

end x25519_mul
end Crypto.X25519.Mul.Standard.RISCV64
