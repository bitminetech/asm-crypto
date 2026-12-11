import Proofs.KzgFrNeg.RISCV64Replay
import Proofs.KzgFrNeg.RISCV64Result
import Proofs.RISCV64.Generated.SailKzgFrNegDecode
import Proofs.X25519Add.Borrow
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.HMACSHA256.BorrowedNative
import Proofs.HMACSHA256.RISCV64Frame
import Proofs.BlsFpSqrt.ARMStandardRestricted

namespace Crypto.KzgFrNeg.RISCV64

open Crypto.Baseline
open Crypto.X25519.Add (Word)
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write
  allPerm_true_iff)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions SailTransfer within_scope aligned_link)
open Crypto.Poly1305.RISCV64 (LeafGrants SameLeafAddresses loaded Replay ScheduledExecution Op decodeChunk)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpSqrt.ARM64.Restricted
  (restrictMem restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec restricted_scope)

def codeRegion (base : Addr) : Region := ⟨base, 172⟩
def resultAddr (s : CPU) := s.reg 11#5
def inputAddr (s : CPU) := s.reg 10#5
def fieldRegion (base : Addr) : Region := ⟨base, 32⟩
def constantRegion (base : Addr) : Region := ⟨base + BitVec.ofNat 64 riscvModulusOffset, 32⟩
def callScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := ((codeRegion base).Contains p ∨ (constantRegion base).Contains p) ∨
    ((fieldRegion (inputAddr s)).Contains p ∧ ¬(fieldRegion (resultAddr s)).Contains p)
  exclusive p := (fieldRegion (resultAddr s)).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  code : loaded riscvInstructions base cpu
  baseAligned : base.toNat % 8 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  resultAligned : (resultAddr cpu).toNat % 8 = 0
  inputAligned : (inputAddr cpu).toNat % 8 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  codeExtent : (codeRegion base).Valid
  constantExtent : (constantRegion base).Valid
  constantMatch : memoryWords cpu (base + BitVec.ofNat 64 riscvModulusOffset) = modulusWords
  valid : (memoryWords cpu (inputAddr cpu)).value < modulus
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  inputExtent : (fieldRegion (inputAddr cpu)).Valid
  separateCode : (fieldRegion (resultAddr cpu)).Disjoint (codeRegion base)
  separateConstant : (fieldRegion (resultAddr cpu)).Disjoint (constantRegion base)
  executable : cpu.mem.canExec base 172 = true
  writable : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true
  constantReadable : ∀ p, (constantRegion base).Contains p → cpu.mem.canRead p 1 = true
  inputReadable : ∀ p, (fieldRegion (inputAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  separateInput : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (inputAddr cpu))

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (callScope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (callScope base c.cpu) (event tick state)

set_option maxRecDepth 8192 in
private theorem Invocation.grants {base : Addr} (c : Invocation base) :
    LeafGrants leaf base c.cpu := by
  have left : c.cpu.mem.canRead (inputAddr c.cpu) 32 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ c.inputExtent c.inputReadable 0 32 (by change 0 + 32 ≤ 32; decide)
  have result : c.cpu.mem.canWrite (resultAddr c.cpu) 32 = true := by
    simpa only [BitVec.add_zero] using caller_region_write _ _ c.resultExtent c.writable 0 32 (by change 0 + 32 ≤ 32; decide)
  have executable : c.cpu.mem.canExec base 170 = true :=
    (allPerm_true_iff _ _ _ _).mpr (fun i hi => (allPerm_true_iff _ _ _ _).mp c.executable i (by omega))
  have aligned : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  have extent : leaf.size = 170 := by decide +kernel
  refine ⟨aligned, by rw [extent]; exact executable, ?_, ?_, ?_, ?_⟩
  · exact left
  · exact c.inputAligned
  · exact c.resultAligned
  · exact result

private theorem Invocation.codeHeld {base : Addr} (c : Invocation base) (i : Nat) (within : i < 172) :
    (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) :=
  Or.inl (Or.inl (Or.inl (caller_region_contains_offset _ c.codeExtent _ within)))

private theorem resultByteHeld {base : Addr} (c : Invocation base) (i : Fin 4) (j : Fin 8) :
    (callScope base c.cpu).protected
      (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.resultExtent _ (by
    change 8 * i.val + j.val < 32
    have := i.isLt
    have := j.isLt
    omega)

def input (s : CPU) := memoryWords s (inputAddr s)
def answer (s : CPU) := negateWords (input s)

structure NegResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  status : out.reg 10#5 = 0
  exactWords : memoryWords out (resultAddr c.cpu) = answer c.cpu
  fieldValue : Crypto.KzgFrNeg.Result (input c.cpu).bytes
    (memoryWords out (resultAddr c.cpu)).bytes
  returnPc : out.pc = c.cpu.reg 1#5
  saved : ∀ r ∉ localClobbers, out.reg r = c.cpu.reg r
  outside : ∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

def run (s : CPU) := Crypto.Poly1305.RISCV64.execute program s

attribute [local irreducible] run

private structure SerialResult {base : Addr} (c : Invocation base) (serialState : CPU) : Prop where
  memory : serialState.mem = writeResult c.cpu.mem (resultAddr c.cpu) (answer c.cpu)
  returns : serialState.pc = c.cpu.reg 1#5 &&& ~~~(1#64)
  reference : Crypto.KzgFrNeg.Result (input c.cpu).bytes (answer c.cpu).bytes
  status : serialState.reg 10#5 = 0
  registers : ∀ r ∉ localClobbers, serialState.reg r = c.cpu.reg r

private theorem Invocation.pool_read {base : Addr} (c : Invocation base) :
    c.cpu.mem.canRead (base + BitVec.ofNat 64 riscvModulusOffset) 32 = true := by
  have read := caller_region_read c.cpu.mem (constantRegion base) c.constantExtent
    c.constantReadable 0 32 (show 0 + 32 ≤ 32 by decide)
  simpa only [constantRegion, BitVec.add_zero] using read

private theorem Invocation.pool_aligned {base : Addr} (c : Invocation base) :
    (base + BitVec.ofNat 64 riscvModulusOffset).toNat % 8 = 0 := by
  have offset : (BitVec.ofNat 64 riscvModulusOffset).toNat % 8 = 0 := by decide +kernel
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64),
    Nat.add_mod, c.baseAligned, offset] <;> rfl

private theorem native_path {base : Addr} (c : Invocation base) :
    ∃ a b d, Path base c.cpu a b d :=
  path c.cpu c.pc c.code c.grants c.pool_read c.pool_aligned

set_option maxRecDepth 8192 in
private theorem serial_result {base : Addr} (c : Invocation base) : SerialResult c (run c.cpu) := by
  have effect : (run c.cpu).mem = writeResult c.cpu.mem (resultAddr c.cpu) (answer c.cpu) ∧
      (run c.cpu).pc = c.cpu.reg 1#5 &&& ~~~(1#64) ∧
      Crypto.KzgFrNeg.Result (input c.cpu).bytes (answer c.cpu).bytes ∧
      (run c.cpu).reg 10#5 = 0 := by
    simpa only [run, resultAddr, inputAddr, answer, input] using serial c.cpu (by rw [c.pc]; exact c.constantMatch) c.valid
      c.resultExtent (by rw [c.pc]; exact c.constantExtent) (by rw [c.pc]; exact c.separateConstant)
  have regs : ∀ r ∉ localClobbers, (run c.cpu).reg r = c.cpu.reg r := by
    intro r keep
    simpa only [run] using native_registers c.cpu r keep
  exact ⟨effect.1, effect.2.1, effect.2.2.1, effect.2.2.2, regs⟩

private theorem result_word {base : Addr} (c : Invocation base) {serialState out : CPU}
    (agreement : BorrowAgreement (callScope base c.cpu).protected serialState out)
    (memory : serialState.mem = writeResult c.cpu.mem (resultAddr c.cpu) (answer c.cpu)) (i : Fin 4) :
    out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) = nthWord (answer c.cpu) i.val := by
  have same : out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      serialState.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) :=
    read64_eq_of_cells _ (fun j => (agreement.memory _ (resultByteHeld c i j)).symm)
  rw [same, memory, writeResult, writeWords_word _ _ _ _ _ i.isLt (by decide)]

private theorem result_words {base : Addr} (c : Invocation base) {serialState out : CPU}
    (agreement : BorrowAgreement (callScope base c.cpu).protected serialState out)
    (memory : serialState.mem = writeResult c.cpu.mem (resultAddr c.cpu) (answer c.cpu)) :
    memoryWords out (resultAddr c.cpu) = answer c.cpu := by
  have word := result_word c agreement memory
  have h0 := word 0
  have h1 := word 1
  have h2 := word 2
  have h3 := word 3
  generalize answer c.cpu = w at h0 h1 h2 h3 ⊢
  cases w
  simp [memoryWords, nthWord] at h0 h1 h2 h3 ⊢
  exact ⟨h0, h1, h2, h3⟩

private theorem transport_result {base : Addr} (c : Invocation base) {serialState out : CPU}
    (serial : SerialResult c serialState)
    (agreement : BorrowAgreement (callScope base c.cpu).protected serialState out) :
    NegResult c out := by
  obtain ⟨memory, returns, reference, status, regs⟩ := serial
  have result := result_words c agreement memory
  have reg (r : Reg) : out.reg r = serialState.reg r := by simp [CPU.reg, agreement.registers]
  refine ⟨(reg _).trans status, result, by rw [result]; exact reference,
    agreement.pc.symm.trans (returns.trans (aligned_link _ c.returnAligned)),
    fun r keep => (reg r).trans (regs r keep), ?_⟩
  intro p held outside
  refine (agreement.memory p held).symm.trans ?_
  rw [memory, writeResult]
  apply writeWords_outside
  exact caller_outside_delta _ c.resultExtent p outside

private theorem protected_code {base : Addr} (c : Invocation base) (i : Nat)
    (inside : i < byteLength riscvInstructions) :
    (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) := by
  have length : byteLength riscvInstructions = 170 := by decide +kernel
  exact c.codeHeld i (by omega)

private noncomputable def borrowedCPU {base : Addr} (c : Invocation base) : CPU :=
  c.cpu.write (restrictMem (callScope base c.cpu) c.cpu.mem)

private theorem borrowed_words {base : Addr} (c : Invocation base) (p : Addr) :
    memoryWords (borrowedCPU c) p = memoryWords c.cpu p := by
  simp only [borrowedCPU, CPU.write, memoryWords, restricted_read64]

private noncomputable def borrowedCall {base : Addr} (c : Invocation base) : Invocation base where
  cpu := borrowedCPU c
  pc := c.pc
  code := by simpa only [borrowedCPU, CPU.write, loaded, restricted_read8] using c.code
  baseAligned := c.baseAligned
  stackAligned := c.stackAligned
  resultAligned := c.resultAligned
  inputAligned := c.inputAligned
  returnAligned := c.returnAligned
  codeExtent := c.codeExtent
  constantExtent := c.constantExtent
  constantMatch := (borrowed_words c _).trans c.constantMatch
  valid := by rw [show inputAddr (borrowedCPU c) = inputAddr c.cpu from rfl, borrowed_words]; exact c.valid
  resultExtent := c.resultExtent
  inputExtent := c.inputExtent
  separateCode := c.separateCode
  separateConstant := c.separateConstant
  separateInput := c.separateInput
  executable := (restricted_exec c.codeHeld).trans c.executable
  writable p hit := (restricted_write (fun i hi => by
    have eq : i = 0 := by omega
    simpa [eq] using hit)).trans (c.writable p hit)
  constantReadable p hit := (restricted_read (fun i hi => by
    have eq : i = 0 := by omega
    subst i
    simpa using (show (callScope base c.cpu).protected p from .inl (.inl (.inr hit))))).trans
    (c.constantReadable p hit)
  inputReadable p hit := (restricted_read (fun i hi => by
    have eq : i = 0 := by omega
    subst i
    simpa using (show (callScope base c.cpu).protected p from
      .inl (.inr ⟨hit, fun both => c.separateInput p ⟨both, hit⟩⟩)))).trans (c.inputReadable p hit)

private theorem scheduled_from_replay {base : Addr} (c : Invocation base) (env : c.Environment)
    {serialState : CPU} {events : List (List Access)}
    (checked : Replay riscvInstructions base c.cpu program events serialState)
    (accesses : ∀ e ∈ events, ∀ access ∈ e, CallAccess (callScope base c.cpu) (memoryEvent access))
    (serial : SerialResult c serialState) :
    ∃ out, ScheduledExecution riscvInstructions base env.schedule 0 c.cpu program events out ∧
      NegResult c out ∧
      ∀ e ∈ events, ∀ access ∈ e, CallAccess (callScope base c.cpu) (memoryEvent access) := by
  obtain ⟨out, ran, agreement⟩ := checked.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he access ha => within_scope (accesses e he access ha)) (protected_code c)
  exact ⟨out, ran, transport_result c serial agreement, accesses⟩

private theorem steps_bound {base : Addr} {s serialState : CPU} {events : List (List Access)}
    (checked : Replay riscvInstructions base s program events serialState) : events.length ≤ 46 := by
  rw [checked.event_count]
  decide +kernel

private theorem path_replay {base : Addr} {s : CPU} {a b d : List (List Access)}
    (native : Path base s a b d) :
    Replay riscvInstructions base s program ((a ++ b) ++ d) (run s) := by
  simpa only [run] using native.full

private theorem scheduledNeg {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out a b d, Path base c.cpu a b d ∧
      ScheduledExecution riscvInstructions base env.schedule 0 c.cpu program ((a ++ b) ++ d) out ∧
      ((a ++ b) ++ d).length ≤ 46 ∧ NegResult c out ∧
      ∀ e ∈ (a ++ b) ++ d, ∀ access ∈ e, CallAccess (callScope base c.cpu) (memoryEvent access) := by
  obtain ⟨a, b, d, native⟩ := native_path c
  have checked := path_replay native
  obtain ⟨x, y, z, view⟩ := native_path (borrowedCall c)
  have same : SameLeafAddresses leaf c.cpu (borrowedCPU c) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have trace := path_public native view same
  have owned : ∀ e ∈ (a ++ b) ++ d, ∀ access ∈ e,
      CallAccess (callScope base c.cpu) (memoryEvent access) := by
    rw [trace]
    exact view.full.borrowed_accesses (restricted_scope _ _)
  obtain ⟨out, ran, result, accesses⟩ := scheduled_from_replay c env checked owned (serial_result c)
  exact ⟨out, a, b, d, native, ran, steps_bound checked, result, accesses⟩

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
  result := NegResult
  stepBound := fun _ => 46
  scheduled := fun {base} c env events out => ScheduledExecution riscvInstructions base env.schedule 0 c.cpu program events out
  costed := fun {base} c env profile events out cost =>
    ScheduledExecution riscvInstructions base env.schedule 0 c.cpu program events out ∧ cost = (events.map profile).sum
  samePublic a b := SameLeafAddresses leaf a.cpu b.cpu

namespace kzg_fr_neg

def symbolicRequirements : Stateless.Requirements := specification.requirements

theorem symbolicEqual : Stateless.Equal symbolicRequirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base call env
    obtain ⟨out, a, b, d, _, native, bound, result, allowed⟩ := scheduledNeg call env
    refine ⟨out, (a ++ b) ++ d, native, bound, result, ?_⟩
    intro e he access ha
    obtain ⟨access, here, rfl⟩ := List.mem_map.mp ha
    exact allowed e he access here
  · intro base a b envA envB same profile
    obtain ⟨outA, a₁, b₁, d₁, runA, scheduledA, _, _, _⟩ := scheduledNeg a envA
    obtain ⟨outB, a₂, b₂, d₂, runB, scheduledB, _, _, _⟩ := scheduledNeg b envB
    have trace := path_public runA runB same
    rw [← trace] at scheduledB
    exact ⟨outA, outB, (a₁ ++ b₁) ++ d₁, _, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost h
    exact h.1

structure SailEnvironment {base : Addr} (call : Invocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ChunkCodePlacement riscvInstructions base call.cpu.mem
  executable : ∀ tick cpu, cpu.mem.canExec base (byteLength riscvInstructions + 2) = true →
    (legacy.schedule.advance tick cpu).canExec base (byteLength riscvInstructions + 2) = true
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
    have certify (m : Machine) (i : Nat) (profile : DecodeProfile m) (inside : i < riscvInstructions.length) :
        ChunkImageDecodeAt polyInstruction decodeChunk riscvInstructions m i := by
      have all : checkedKzgFrNegStarts = List.range riscvInstructions.length := by decide +kernel
      have selected : i ∈ checkedKzgFrNegStarts := by
        rw [all]
        exact List.mem_range.mpr inside
      exact kzgfrnegDecodeAtStarts m profile i selected
    have valid : (riscvInstructions.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel
    obtain ⟨_, _, _, _, _, checked, _, _, allowed⟩ := scheduledNeg call env.legacy
    have trace := ScheduledExecution.events_eq native checked
    have facts := ScheduledExecution.placement native call.code env.placement (by
      intro i hi
      have length : byteLength riscvInstructions = 170 := by decide +kernel
      exact call.codeHeld i (by omega)) env.executable (by
      intro e he access ha kind
      exact data_window_of_scope (allowed e (trace ▸ he) access ha) env.ram kind)
    exact ScheduledExecution.to_sail native facts valid certify env.board env.initial

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal symbolicEqual (fun _ _ => 1) (fun run => run.1)

#print axioms equal
end kzg_fr_neg
end Crypto.KzgFrNeg.RISCV64
