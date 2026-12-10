import Proofs.Ed25519FeMul.RISCV64Public
import Proofs.Ed25519FeMul.RISCV64Result
import Proofs.Ed25519FeMul.RISCV64SailReplay
import Proofs.X25519Add.Borrow
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.HMACSHA256.BorrowedNative
import Proofs.HMACSHA256.RISCV64Frame

namespace Crypto.Ed25519.FeMul.RISCV64

open Crypto.Baseline
open Crypto.X25519.Add (Word Words Words.bytes fieldRegion scope fixed_protected)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.X25519.Mul.RISCV64 (stackBase stackImage answer nthWord Grants)
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write
  allPerm_true_iff)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions SailTransfer within_scope aligned_link)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded Replay ScheduledExecution Op decodeChunk)
open Crypto.Keccak256 (byteLength)

def codeRegion (base : Addr) : Region := ⟨base, 670⟩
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
  scratchOutput : (scratchRegion cpu).Disjoint (fieldRegion (resultAddr cpu))
  scratchCode : (scratchRegion cpu).Disjoint (codeRegion base)
  separateLeft : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (leftAddr cpu))
  separateRight : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (rightAddr cpu))
  separateCode : (fieldRegion (resultAddr cpu)).Disjoint (codeRegion base)
  executable : cpu.mem.canExec base 670 = true
  writable : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true
  leftReadable : ∀ p, (fieldRegion (leftAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  rightReadable : ∀ p, (fieldRegion (rightAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  scratchReadable : ∀ p, (scratchRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  scratchWritable : ∀ p, (scratchRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (callScope base cpu) cpu.mem

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (callScope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (callScope base c.cpu) (event tick state)

private theorem Invocation.codeRights {base : Addr} (c : Invocation base) :
    CodeGrants instructions base c.cpu := by
  have length : byteLength instructions = 668 := by decide +kernel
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

private theorem Invocation.grants {base : Addr} (c : Invocation base) : Grants (Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu) := by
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
  obtain ⟨pMem,pSP,pLR,pOut,pLeft,pRight⟩ := permutation_facts c.cpu
  change (Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu).reg 2 = _ at pSP
  change (Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu).reg 10 = _ at pOut
  change (Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu).reg 11 = _ at pLeft
  change (Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu).reg 12 = _ at pRight
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu).reg 11).toNat % 8 = 0 ∧
      (Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu).mem.canRead
        ((Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu).reg 11) 32 = true
    rw [pLeft, pMem]; exact ⟨c.leftAligned, left⟩
  · change ((Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu).reg 12).toNat % 8 = 0 ∧
      (Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu).mem.canRead
        ((Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu).reg 12) 32 = true
    rw [pRight, pMem]; exact ⟨c.rightAligned, right⟩
  · simpa only [stackBase, pSP] using aligned_scratch c.cpu c.stackAligned
  · simpa only [stackBase, pSP, pMem] using stackRead
  · simpa only [stackBase, pSP, pMem] using stackWrite
  · change ((Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu).reg 10).toNat % 8 = 0 ∧
      (Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu).mem.canWrite
        ((Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu).reg 10) 32 = true
    rw [pOut, pMem]; exact ⟨c.resultAligned, result⟩

private theorem Invocation.codeHeld {base : Addr} (c : Invocation base) (i : Nat) (within : i < 670) :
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


/-- Internal restricted-view result. The public machine contract must lift this to ambient memory. -/
structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  exactBytes : (memoryWords out (resultAddr c.cpu)).bytes =
    reference (memoryWords c.cpu (leftAddr c.cpu)).bytes (memoryWords c.cpu (rightAddr c.cpu)).bytes
  rfcResidue : EthLib.Base.ByteOrder.ofLE (memoryWords out (resultAddr c.cpu)).bytes % rfcPrime =
    rfcProduct (memoryWords c.cpu (leftAddr c.cpu)).bytes (memoryWords c.cpu (rightAddr c.cpu)).bytes
  status : out.reg 10#5 = 0
  returnPc : out.pc = c.cpu.reg 1#5
  saved : ∀ r ∉ localClobbers, out.reg r = c.cpu.reg r
  outside : ∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    ¬(scratchRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem scheduleSerial {base : Addr} (c : Invocation base) (env : c.Environment)
    {serialState : CPU} {events : List (List Access)}
    (checked : Replay instructions base c.cpu program events serialState)
    (serial : serialState = Crypto.Poly1305.RISCV64.execute program c.cpu) :
    ∃ out, ScheduledExecution instructions base env.schedule 0 c.cpu program events out ∧
      events.length ≤ 236 ∧ Result c out ∧
      ∀ e ∈ events, ∀ access ∈ e, CallAccess (callScope base c.cpu) (memoryEvent access) := by
  have accesses := checked.borrowed_accesses c.permissions
  have code (i : Nat) (inside : i < byteLength instructions) :
      (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) := by
    have length : byteLength instructions = 668 := by decide +kernel
    exact c.codeHeld i (by omega)
  obtain ⟨out, ran, agreement⟩ := checked.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he access ha => within_scope (accesses e he access ha)) code
  have facts := serial_result c.cpu
  obtain ⟨memory,stack,returns,status,exactAnswer⟩ := facts
  rw [← serial] at memory stack returns status
  have reg (r : Reg) : out.reg r = serialState.reg r := by simp [CPU.reg, agreement.registers]
  have word (i : Fin 4) : out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (answer (Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu)) i.val := by
    have same : out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        serialState.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) :=
      read64_eq_of_cells _ (fun j => (agreement.memory _ (resultByteHeld c i j)).symm)
    rw [same, memory]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have result : memoryWords out (resultAddr c.cpu) = answer (Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu) := by
    have h0 := word 0
    have h1 := word 1
    have h2 := word 2
    have h3 := word 3
    generalize answer (Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu) = w at h0 h1 h2 h3 ⊢
    cases w
    simp [memoryWords, nthWord] at h0 h1 h2 h3 ⊢
    exact ⟨h0,h1,h2,h3⟩
  have bytes : (memoryWords out (resultAddr c.cpu)).bytes =
      reference (memoryWords c.cpu (leftAddr c.cpu)).bytes (memoryWords c.cpu (rightAddr c.cpu)).bytes := by
    rw [result]
    exact exactAnswer
  refine ⟨out, ran, by rw [checked.event_count]; decide +kernel, ?_, accesses⟩
  refine ⟨bytes, by rw [bytes]; exact reference_rfc _ _, ?_,
    agreement.pc.symm.trans (returns.trans (aligned_link _ c.returnAligned)), ?_, ?_⟩
  · exact (reg 10#5).trans status
  · intro r keep
    rw [reg r, serial]
    exact native_registers c.cpu r keep
  · intro p held outside outsideStack
    refine (agreement.memory p held).symm.trans ?_
    rw [memory, stackImage]
    obtain ⟨pMem,pSP,_,_,_,_⟩ := permutation_facts c.cpu
    change (Crypto.Poly1305.RISCV64.execute argumentPermutation c.cpu).reg 2 = _ at pSP
    simp only [stackBase, pSP, pMem]
    exact (writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.resultExtent _ outside)).trans
      (writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.scratchExtent _ outsideStack))

def run (s : CPU) := Crypto.Poly1305.RISCV64.execute program s

attribute [local irreducible] run

set_option maxRecDepth 16384 in
private theorem scheduledMul {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay instructions base c.cpu program events (run c.cpu) ∧
      ScheduledExecution instructions base env.schedule 0 c.cpu program events out ∧
      events.length ≤ 236 ∧ Result c out ∧
      ∀ e ∈ events, ∀ access ∈ e, CallAccess (callScope base c.cpu) (memoryEvent access) := by
  obtain ⟨events, native⟩ := native_trace c.cpu c.pc c.code c.codeRights c.grants
  have path : Replay instructions base c.cpu program events (run c.cpu) := by simpa only [run] using native
  obtain ⟨out, scheduled, bound, result, access⟩ := scheduleSerial c env path (by unfold run; rfl)
  exact ⟨out, events, path, scheduled, bound, result, access⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => callScope base c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 236
  scheduled := fun {base} c env events out => ScheduledExecution instructions base env.schedule 0 c.cpu program events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution instructions base env.schedule 0 c.cpu program events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu



def symbolicRequirements : Stateless.Requirements := specification.requirements

theorem symbolicEqual : Stateless.Equal symbolicRequirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduledMul call env
    refine ⟨out, _, native, bound, result, ?_⟩
    intro e he access ha
    obtain ⟨access, here, rfl⟩ := List.mem_map.mp ha
    exact allowed e he access here
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduledMul a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduledMul b envB
    have trace := public_trace runA runB same
    rw [← trace] at scheduledB
    exact ⟨outA, outB, eventsA, _, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost h
    exact h.1


structure SailEnvironment {base : Addr} (call : Invocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ChunkCodePlacement instructions base call.cpu.mem
  suffix : call.cpu.mem.read16 (base + 668#64) = returnFetchSuffix
  executable : ∀ tick cpu, cpu.mem.canExec base (byteLength instructions + 2) = true →
    (legacy.schedule.advance tick cpu).canExec base (byteLength instructions + 2) = true
  ram : ∀ p, (callScope base call.cpu).protected p → RAMWindow p 1

set_option maxRecDepth 8192 in
def sailTransfer : SailTransfer specification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out native
    have certify (m : Machine) (i : Nat) (profile : DecodeProfile m) (inside : i < instructions.length) :
        ChunkImageDecodeAt polyInstruction decodeChunk instructions m i :=
      sail_decode m i profile inside
    have valid : (instructions.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel
    obtain ⟨_, _, _, checked, _, _, allowed⟩ := scheduledMul call env.legacy
    have trace := ScheduledExecution.events_eq native checked
    have facts := ScheduledExecution.placement native call.code env.placement (by
      intro i hi
      have length : byteLength instructions = 668 := by decide +kernel
      exact call.codeHeld i (by omega)) env.executable (by
      intro e he access ha kind
      exact data_window_of_scope (allowed e (trace ▸ he) access ha) env.ram kind)
    exact ScheduledExecution.to_sail native facts valid certify env.board env.initial

namespace restricted_ed25519_fe_mul

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal symbolicEqual (fun _ => ()) (fun run => run.1)

end restricted_ed25519_fe_mul
end Crypto.Ed25519.FeMul.RISCV64
