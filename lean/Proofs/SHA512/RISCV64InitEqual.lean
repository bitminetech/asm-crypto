import Proofs.SHA512.InitNoRead
import Proofs.SHA512.RISCV64Replay
import Proofs.BlsFpSqrt.ARMStandardRestricted
import Proofs.SHA512.InitIV
import Proofs.RISCV64.Generated.SailSHA512InitDecode
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.HMACSHA256.RegionSlice
import Proofs.HMACSHA256.BorrowedNative
import Proofs.HMACSHA256.RISCV64Frame

namespace Crypto.SHA512.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write
  allPerm_true_iff)
open Crypto.HMACSHA256 (BorrowedNative regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions SailTransfer within_scope aligned_link)
open Crypto.Poly1305.RISCV64 (LeafGrants LeafImage loaded Replay ScheduledExecution Op decodeChunk)
open Crypto.Keccak256 (byteLength)

def stateRegion (s : CPU) : Region := ⟨buffer s, 200⟩
def writtenRegion (s : CPU) : Region := regionSlice (stateRegion s) 0 72
def codeRegion (base : Addr) : Region := ⟨base, 82⟩
def ivRegion (s : CPU) : Region := ⟨pool s, 64⟩

def initScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (ivRegion s).Contains p ∨
    ((stateRegion s).Contains p ∧ ¬(writtenRegion s).Contains p)
  exclusive p := (writtenRegion s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  code : loaded RISCV64Code base cpu
  baseAligned : base.toNat % 8 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stateAligned : (buffer cpu).toNat % 8 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  stateExtent : (stateRegion cpu).Valid
  codeExtent : (codeRegion base).Valid
  ivExtent : (ivRegion cpu).Valid
  stateCode : (stateRegion cpu).Disjoint (codeRegion base)
  stateIV : (stateRegion cpu).Disjoint (ivRegion cpu)
  executable : cpu.mem.canExec base 82 = true
  writable : ∀ p, (writtenRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  ivReadable : ∀ p, (ivRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  ivBytes : ∀ j : Fin 64, cpu.mem.read8 (pool cpu + BitVec.ofNat 64 j.val) = RISCV64IV[j.val]!.toBitVec

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (initScope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (initScope base c.cpu) (event tick state)

@[simp] private theorem written_base (s : CPU) : (writtenRegion s).base = buffer s := by
  simp [writtenRegion, regionSlice, stateRegion]

private theorem Invocation.writtenExtent {base : Addr} (c : Invocation base) : (writtenRegion c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stateExtent (by change 0 + 72 ≤ 200; decide)

private theorem Invocation.inside {base : Addr} (c : Invocation base) (p : Addr)
    (h : (writtenRegion c.cpu).Contains p) : (stateRegion c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stateExtent (by change 0 + 72 ≤ 200; decide) p h

private theorem Invocation.operands {base : Addr} (c : Invocation base) : Operands c.cpu := by
  constructor
  intro i hi j
  let addr := pool c.cpu + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val
  have iv : (ivRegion c.cpu).Contains addr := by
    unfold addr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.ivExtent _ (by change 8 * i + j.val < 64; have := j.isLt; omega)
  have away := caller_outside_delta _ c.writtenExtent addr (fun hit => c.stateIV addr ⟨c.inside addr hit, iv⟩)
  simpa only [written_base, addr] using away

private theorem Invocation.grants {base : Addr} (c : Invocation base) :
    LeafGrants leaf base (middleEntry c.cpu) := by
  unfold middleEntry
  rw [start_effect]
  have readable : c.cpu.mem.canRead (pool c.cpu) 64 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ c.ivExtent c.ivReadable 0 64 (by change 0 + 64 ≤ 64; decide)
  have writable : c.cpu.mem.canWrite (buffer c.cpu) 72 = true := by
    simpa only [BitVec.add_zero, written_base] using caller_region_write _ _ c.writtenExtent c.writable 0 72 (by change 0 + 72 ≤ 72; decide)
  refine ⟨by have := c.baseAligned; omega, ?_, ?_, ?_, ?_, ?_⟩
  · change c.cpu.mem.canExec base 80 = true
    change c.cpu.mem.allPerm (·.x) base 80 = true
    exact (allPerm_true_iff _ _ _ _).mpr (fun i hi => (allPerm_true_iff _ _ _ _).mp c.executable i (by omega))
  · simpa [leaf, LeafImage.source] using readable
  · have align : (pool c.cpu).toNat % 8 = 0 := by
      rw [pool, c.pc, BitVec.toNat_add]
      change ((base.toNat + 2872) % 2 ^ 64) % 8 = 0
      have := c.baseAligned
      omega
    simpa [leaf, LeafImage.source, Crypto.RISCV64.Width.bytes] using align
  · simpa [leaf, LeafImage.target, buffer] using c.stateAligned
  · simpa [leaf, LeafImage.target, buffer] using writable

private theorem Invocation.readReference {base : Addr} (c : Invocation base) (i : Fin 8) :
    readIV c.cpu i.val = derivedIV i := by
  exact read_iv _ _ (fun j => by rw [c.ivBytes, target_iv_bytes.2]) i

structure InitResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  words : ∀ i : Fin 8, out.mem.read64 (buffer c.cpu + BitVec.ofNat 64 (8 * i.val)) = (EthLib.Cryptography.Hash.Sha512.IV.get i).toBitVec
  count : out.mem.read64 (buffer c.cpu + 64#64) = 0#64
  status : out.reg 10#5 = 0#64
  returns : out.pc = c.cpu.reg 1#5
  regs : ∀ r, untouched r → r ≠ 10#5 → out.reg r = c.cpu.reg r
  unchanged : ∀ p, (initScope base c.cpu).protected p → ¬(writtenRegion c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem stateWordHeld {base : Addr} (c : Invocation base) (i : Fin 9) (j : Fin 8) :
    (initScope base c.cpu).protected (buffer c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← written_base]
  exact caller_region_contains_offset _ c.writtenExtent _ (by change 8 * i.val + j.val < 72; have := i.isLt; have := j.isLt; omega)

private theorem Invocation.codeHeld {base : Addr} (c : Invocation base) (i : Nat) (hi : i < 82) :
    (initScope base c.cpu).protected (base + BitVec.ofNat 64 i) :=
  .inl (.inl (caller_region_contains_offset _ c.codeExtent i hi))

open Crypto.BlsFpSqrt.ARM64.Restricted
  (restrictMem restricted_read8 restricted_read restricted_write restricted_exec restricted_scope)

private noncomputable def borrowedCPU {base : Addr} (c : Invocation base) : CPU :=
  c.cpu.write (restrictMem (initScope base c.cpu) c.cpu.mem)

private noncomputable def borrowedCall {base : Addr} (c : Invocation base) : Invocation base where
  cpu := borrowedCPU c
  pc := c.pc
  code := by simpa only [borrowedCPU, CPU.write, loaded, restricted_read8] using c.code
  baseAligned := c.baseAligned
  stackAligned := c.stackAligned
  stateAligned := c.stateAligned
  returnAligned := c.returnAligned
  stateExtent := c.stateExtent
  codeExtent := c.codeExtent
  ivExtent := c.ivExtent
  stateCode := c.stateCode
  stateIV := c.stateIV
  executable := (restricted_exec c.codeHeld).trans c.executable
  writable p hit := (restricted_write (fun i hi => by
    have zero : i = 0 := by omega
    simpa [zero] using hit)).trans (c.writable p hit)
  ivReadable p hit := (restricted_read (fun i hi => by
    have zero : i = 0 := by omega
    simpa [zero] using (show (initScope base c.cpu).protected p from .inl (.inr (.inl hit))))).trans
    (c.ivReadable p hit)
  ivBytes i := (restricted_read8 _ _ _).trans (c.ivBytes i)

def observations (s : CPU) (mid : List (List Access)) := startEvents s ++ mid ++ endEvents s

attribute [local irreducible] rvRun


private noncomputable def maskedCPU {base : Addr} (c : Invocation base) : CPU :=
  c.cpu.write (maskStateReads (stateRegion c.cpu) c.cpu.mem)

private noncomputable def maskedCall {base : Addr} (c : Invocation base) : Invocation base where
  cpu := maskedCPU c
  pc := c.pc
  code := by simpa only [maskedCPU, CPU.write, loaded, mask_read8] using c.code
  baseAligned := c.baseAligned
  executable := (mask_canExec _ _ _ _).trans c.executable
  stackAligned := c.stackAligned
  stateAligned := c.stateAligned
  returnAligned := c.returnAligned
  stateExtent := c.stateExtent
  codeExtent := c.codeExtent
  ivExtent := c.ivExtent
  stateIV := c.stateIV
  writable p hit := (mask_canWrite _ _ _ _).trans (c.writable p hit)
  ivReadable p hit := (mask_byteRead (fun inState => c.stateIV p ⟨inState, hit⟩)).trans (c.ivReadable p hit)
  ivBytes i := (mask_read8 _ _ _).trans (c.ivBytes i)
  stateCode := c.stateCode

def NoStateReads {base : Addr} (c : Invocation base) (events : List (List Access)) : Prop :=
  ∀ e ∈ events, ∀ address width, Access.read address width ∈ e →
    ∀ j < width.bytes, ¬(stateRegion c.cpu).Contains (address + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
private theorem scheduledInit {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out mid, Replay RISCV64Code base (middleEntry c.cpu) middleCode mid (finishEntry c.cpu) ∧
      ScheduledExecution RISCV64Code base env.schedule 0 c.cpu rvOps (observations c.cpu mid) out ∧
      (observations c.cpu mid).length ≤ 21 ∧ InitResult c out ∧
      (∀ e ∈ observations c.cpu mid, ∀ a ∈ e, CallAccess (initScope base c.cpu) (memoryEvent a)) ∧
      NoStateReads c (observations c.cpu mid) := by
  obtain ⟨mid, middle, full⟩ := path c.cpu c.pc c.code c.grants
  have effect := rv_effect c.cpu c.operands
  dsimp only at effect
  generalize rvRun c.cpu = serial at full effect
  let view := borrowedCall c
  obtain ⟨viewMid, viewMiddle, viewFull⟩ := path view.cpu view.pc view.code view.grants
  have observed : observations c.cpu mid = observations view.cpu viewMid :=
    trace middle viewMiddle rfl rfl rfl rfl
  have accesses : ∀ e ∈ observations c.cpu mid, ∀ a ∈ e,
      CallAccess (initScope base c.cpu) (memoryEvent a) := by
    rw [observed]
    exact viewFull.borrowed_accesses (restricted_scope _ _)
  let masked := maskedCall c
  obtain ⟨maskedMid, maskedMiddle, maskedRun⟩ := path masked.cpu masked.pc masked.code masked.grants
  have observedReads : observations c.cpu mid = observations masked.cpu maskedMid :=
    trace middle maskedMiddle rfl rfl rfl rfl
  have noRead : NoStateReads c (observations c.cpu mid) := by
    rw [observedReads]
    exact rv_noDataRead maskedRun (mask_noRead _ _)
  have code (i : Nat) (inside : i < byteLength RISCV64Code) : (initScope base c.cpu).protected (base + BitVec.ofNat 64 i) := by
    have length : byteLength RISCV64Code = 80 := by decide +kernel
    exact c.codeHeld i (by omega)
  obtain ⟨out, ran, same⟩ := full.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e present a ha => within_scope (accesses e present a ha)) code
  obtain ⟨memory, status, returns, regs⟩ := effect
  have reg (r : Reg) : out.reg r = serial.reg r := by simp [CPU.reg, same.registers]
  have word (i : Fin 9) : out.mem.read64 (buffer c.cpu + BitVec.ofNat 64 (8 * i.val)) = outputWord c.cpu i.val := by
    have agree : out.mem.read64 (buffer c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        serial.mem.read64 (buffer c.cpu + BitVec.ofNat 64 (8 * i.val)) :=
      read64_eq_of_cells _ (fun j => (same.memory _ (stateWordHeld c i j)).symm)
    rw [agree, memory, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  refine ⟨out, mid, middle, ran, ?_,
    ⟨?_, word 8, (reg _).trans status, same.pc.symm.trans (returns.trans (aligned_link _ c.returnAligned)),
      fun r kept away => (reg r).trans (regs r kept away), ?_⟩, accesses, noRead⟩
  · have events := full.event_count
    change (observations c.cpu mid).length = rvOps.length at events
    rw [events]
    decide +kernel
  · intro i
    exact (word ⟨i.val, by have := i.isLt; omega⟩).trans (by
      simp only [outputWord, if_pos i.isLt]
      exact (c.readReference i).trans (Crypto.Reference.sha512InitialWord_eq_ethlib i))
  · intro p held outside
    refine (same.memory p held).symm.trans ?_
    rw [memory]
    apply writeWords_outside
    simpa only [written_base] using caller_outside_delta _ c.writtenExtent p outside

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => initScope base c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := InitResult
  stepBound := fun _ => 21
  scheduled := fun {base} c env events out =>
    ScheduledExecution RISCV64Code base env.schedule 0 c.cpu rvOps events out ∧ NoStateReads c events
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution RISCV64Code base env.schedule 0 c.cpu rvOps events out ∧ NoStateReads c events ∧ cost = events.length
  samePublic a b := a.cpu.pc = b.cpu.pc ∧ a.cpu.reg 2#5 = b.cpu.reg 2#5 ∧
    buffer a.cpu = buffer b.cpu ∧ a.cpu.reg 1#5 = b.cpu.reg 1#5

namespace sha512_init

def symbolicRequirements : Stateless.Requirements := specification.requirements

theorem symbolicEqual : Stateless.Equal symbolicRequirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, mid, _, native, bound, result, allowed, noRead⟩ := scheduledInit call env
    refine ⟨out, _, ⟨native, noRead⟩, bound, result, ?_⟩
    intro e he a ha
    obtain ⟨aa, here, rfl⟩ := List.mem_map.mp ha
    exact allowed e he aa here
  · intro base a b envA envB same _
    obtain ⟨outA, midA, runA, scheduledA, _, _, _, noReadA⟩ := scheduledInit a envA
    obtain ⟨outB, midB, runB, scheduledB, _, _, _, noReadB⟩ := scheduledInit b envB
    have observed : observations a.cpu midA = observations b.cpu midB :=
      trace runA runB same.1 same.2.1 same.2.2.1 same.2.2.2
    rw [← observed] at scheduledB noReadB
    exact ⟨outA, outB, observations a.cpu midA, _, ⟨scheduledA, noReadA, rfl⟩, ⟨scheduledB, noReadB, rfl⟩⟩
  · intro base c env profile events out cost h
    exact ⟨h.1, h.2.1⟩

structure SailEnvironment {base : Addr} (call : Invocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ChunkCodePlacement RISCV64Code base call.cpu.mem
  codeExecutable : ∀ tick cpu, cpu.mem.canExec base (byteLength RISCV64Code + 2) = true →
    (legacy.schedule.advance tick cpu).canExec base (byteLength RISCV64Code + 2) = true
  ram : ∀ p, (initScope base call.cpu).protected p → RAMWindow p 1

set_option maxRecDepth 8192 in
def sailTransfer : SailTransfer specification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out admitted
    have path := admitted.1
    have certify (m : Machine) (i : Nat) (profile : DecodeProfile m) (inside : i < RISCV64Code.length) :
        ChunkImageDecodeAt polyInstruction decodeChunk RISCV64Code m i := by
      apply sha512initDecodePart0 m profile i
      have same : sha512initDecodeStarts0 = List.range RISCV64Code.length := by decide +kernel
      rw [same]
      exact List.mem_range.mpr inside
    have valid : (RISCV64Code.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel
    obtain ⟨_, _, _, checked, _, _, allowed, _⟩ := scheduledInit call env.legacy
    have observed := ScheduledExecution.events_eq path checked
    have facts := ScheduledExecution.placement path call.code env.placement (by
      intro i hi
      have length : byteLength RISCV64Code = 80 := by decide +kernel
      exact call.codeHeld i (by omega)) env.codeExecutable (by
      intro e he a ha kind
      exact data_window_of_scope (allowed e (observed ▸ he) a ha) env.ram kind)
    exact ScheduledExecution.to_sail path facts valid certify env.board env.initial

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal symbolicEqual (fun _ => ()) (fun run => ⟨run.1, run.2.1⟩)

#print axioms equal
end sha512_init
end Crypto.SHA512.RISCV64
