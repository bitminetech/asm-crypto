import Proofs.Curve25519Sub.RISCV64Replay
import Proofs.Curve25519Sub.RISCV64Result
import Proofs.RISCV64.Generated.SailCurve25519SubDecode
import Proofs.X25519Add.Borrow
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.HMACSHA256.BorrowedNative
import Proofs.HMACSHA256.RISCV64Frame

namespace Crypto.Curve25519Sub.RISCV64

open Crypto.Baseline
open Crypto.X25519.Add (Word Words Words.bytes fieldRegion scope fixed_protected)
open Crypto.X25519.Add.RISCV64 (memoryWords writeWords)
open Crypto.Reference.Curve25519Sub (RepresentsDifference)
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write
  allPerm_true_iff)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions SailTransfer within_scope aligned_link)
open Crypto.Poly1305.RISCV64 (LeafGrants LeafImage loaded Replay ScheduledExecution Op decodeChunk)
open Crypto.Keccak256 (byteLength)

def codeRegion (base : Addr) : Region := ⟨base, 202⟩
def resultAddr (s : CPU) := s.reg 10#5
def leftAddr (s : CPU) := s.reg 11#5
def rightAddr (s : CPU) := s.reg 12#5
def callScope (base : Addr) (s : CPU) : BorrowScope :=
  scope (resultAddr s) (leftAddr s) (rightAddr s) (codeRegion base).Contains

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
  separateCode : (fieldRegion (resultAddr cpu)).Disjoint (codeRegion base)
  executable : cpu.mem.canExec base 202 = true
  writable : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true
  leftReadable : ∀ p, (fieldRegion (leftAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  rightReadable : ∀ p, (fieldRegion (rightAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  permissions : ScopedPermissions (callScope base cpu) cpu.mem

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (callScope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (callScope base c.cpu) (event tick state)

private theorem Invocation.grants {base : Addr} (c : Invocation base) :
    LeafGrants leftLeaf base c.cpu ∧ LeafGrants rightLeaf base c.cpu := by
  have left : c.cpu.mem.canRead (leftAddr c.cpu) 32 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ c.leftExtent c.leftReadable 0 32 (by change 0 + 32 ≤ 32; decide)
  have right : c.cpu.mem.canRead (rightAddr c.cpu) 32 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ c.rightExtent c.rightReadable 0 32 (by change 0 + 32 ≤ 32; decide)
  have result : c.cpu.mem.canWrite (resultAddr c.cpu) 32 = true := by
    simpa only [BitVec.add_zero] using caller_region_write _ _ c.resultExtent c.writable 0 32 (by change 0 + 32 ≤ 32; decide)
  have executable : c.cpu.mem.canExec base 200 = true :=
    (allPerm_true_iff _ _ _ _).mpr (fun i hi => (allPerm_true_iff _ _ _ _).mp c.executable i (by omega))
  have aligned : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  exact ⟨⟨aligned, executable, left, c.leftAligned, c.resultAligned, result⟩,
    ⟨aligned, executable, right, c.rightAligned, c.resultAligned, result⟩⟩

private theorem Invocation.codeHeld {base : Addr} (c : Invocation base) (i : Nat) (within : i < 202) :
    (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) :=
  fixed_protected (caller_region_contains_offset _ c.codeExtent _ within)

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

def nthWord (w : Words) (i : Nat) : Word :=
  match i with
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high

private theorem store_as_words (s : CPU) (p : Addr) (w : Words) :
    writeWords s p w = Crypto.HMACSHA256.ARM64.writeWords s.mem p (nthWord w) 4 := by
  simp [writeWords, Crypto.HMACSHA256.ARM64.writeWords, nthWord]

def inputA (s : CPU) := memoryWords s (leftAddr s)
def inputB (s : CPU) := memoryWords s (rightAddr s)
def answer (s : CPU) := (subBorrow38 (subBorrow38 (subLimbs (inputA s) (inputB s)))).1

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  exactWords : memoryWords out (resultAddr c.cpu) = answer c.cpu
  fieldValue : RepresentsDifference (inputA c.cpu).bytes (inputB c.cpu).bytes
    (memoryWords out (resultAddr c.cpu)).bytes
  returnPc : out.pc = c.cpu.reg 1#5
  saved : ∀ r ∉ localClobbers, out.reg r = c.cpu.reg r
  outside : ∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

def run (s : CPU) := Crypto.Poly1305.RISCV64.execute program s

attribute [local irreducible] run

set_option maxRecDepth 8192 in
private theorem scheduledSub {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out a b d, Path (base := base) c.cpu a b d ∧
      ScheduledExecution instructions base env.schedule 0 c.cpu program (a ++ b ++ d) out ∧
      (a ++ b ++ d).length ≤ 54 ∧ Result c out ∧
      ∀ e ∈ a ++ b ++ d, ∀ access ∈ e, CallAccess (callScope base c.cpu) (memoryEvent access) := by
  obtain ⟨a, b, d, phases⟩ := path c.cpu c.pc c.code c.grants.1 c.grants.2
  have checked : Replay instructions base c.cpu program (a ++ b ++ d) (run c.cpu) := by
    simpa only [run] using phases.full
  have effect : (run c.cpu).mem = writeWords c.cpu (resultAddr c.cpu) (answer c.cpu) ∧
      (run c.cpu).pc = c.cpu.reg 1#5 &&& ~~~(1#64) ∧
      RepresentsDifference (inputA c.cpu).bytes (inputB c.cpu).bytes (answer c.cpu).bytes := by
    simpa only [run, resultAddr, leftAddr, rightAddr, answer, inputA, inputB] using serial c.cpu
  have regs : ∀ r ∉ localClobbers, (run c.cpu).reg r = c.cpu.reg r := by
    intro r keep
    simpa only [run] using native_registers c.cpu r keep
  generalize run c.cpu = serialState at checked effect regs
  have accesses := checked.borrowed_accesses c.permissions
  have code (i : Nat) (inside : i < byteLength instructions) :
      (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) := by
    have length : byteLength instructions = 200 := by decide +kernel
    exact c.codeHeld i (by omega)
  obtain ⟨out, ran, agreement⟩ := checked.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he access ha => within_scope (accesses e he access ha)) code
  obtain ⟨memory, returns, reference⟩ := effect
  have reg (r : Reg) : out.reg r = serialState.reg r := by simp [CPU.reg, agreement.registers]
  have word (i : Fin 4) : out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (answer c.cpu) i.val := by
    have same : out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        serialState.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) :=
      read64_eq_of_cells _ (fun j => (agreement.memory _ (resultByteHeld c i j)).symm)
    rw [same, memory, store_as_words, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have result : memoryWords out (resultAddr c.cpu) = answer c.cpu := by
    have h0 := word 0
    have h1 := word 1
    have h2 := word 2
    have h3 := word 3
    generalize answer c.cpu = w at h0 h1 h2 h3 ⊢
    cases w
    simp [memoryWords, nthWord] at h0 h1 h2 h3 ⊢
    exact ⟨h0, h1, h2, h3⟩
  refine ⟨out, a, b, d, phases, ran, by rw [checked.event_count]; decide +kernel,
    ⟨result, by rw [result]; exact reference, agreement.pc.symm.trans (returns.trans (aligned_link _ c.returnAligned)),
      fun r keep => (reg r).trans (regs r keep), ?_⟩, accesses⟩
  intro p held outside
  refine (agreement.memory p held).symm.trans ?_
  rw [memory, store_as_words]
  apply writeWords_outside
  exact caller_outside_delta _ c.resultExtent p outside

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
  stepBound := fun _ => 54
  scheduled := fun {base} c env events out => ScheduledExecution instructions base env.schedule 0 c.cpu program events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution instructions base env.schedule 0 c.cpu program events out ∧ cost = events.length
  samePublic a b := SameAddress a.cpu b.cpu



def symbolicRequirements : Stateless.Requirements := specification.requirements

theorem symbolicEqual : Stateless.Equal symbolicRequirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, a, b, d, _, native, bound, result, allowed⟩ := scheduledSub call env
    refine ⟨out, _, native, bound, result, ?_⟩
    intro e he access ha
    obtain ⟨access, here, rfl⟩ := List.mem_map.mp ha
    exact allowed e he access here
  · intro base a b envA envB same _
    obtain ⟨outA, la, ra, da, runA, scheduledA, _, _, _⟩ := scheduledSub a envA
    obtain ⟨outB, lb, rb, db, runB, scheduledB, _, _, _⟩ := scheduledSub b envB
    have trace := path_public runA runB same
    rw [← trace] at scheduledB
    exact ⟨outA, outB, la ++ ra ++ da, _, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost h
    exact h.1

-- The compressed RET may fetch the following two bytes, so bind each
-- linked symbol to its own independently checked continuation.
inductive Entry
  | x25519
  | ed25519

def Entry.afterReturn : Entry → BitVec 16
  | .x25519 => 0x0013
  | .ed25519 => 0xffeb

structure SailEnvironment (entry : Entry) {base : Addr} (call : Invocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ChunkCodePlacement instructions base call.cpu.mem
  suffix : call.cpu.mem.read16 (base + 200#64) = entry.afterReturn
  executable : ∀ tick cpu, cpu.mem.canExec base (byteLength instructions + 2) = true →
    (legacy.schedule.advance tick cpu).canExec base (byteLength instructions + 2) = true
  ram : ∀ p, (callScope base call.cpu).protected p → RAMWindow p 1

set_option maxRecDepth 8192 in
def sailTransfer (entry : Entry) : SailTransfer specification where
  Environment := SailEnvironment entry
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out native
    have certify (m : Machine) (i : Nat) (profile : DecodeProfile m) (inside : i < instructions.length) :
        ChunkImageDecodeAt polyInstruction decodeChunk instructions m i := by
      have all : curve25519SubStarts0 ++ curve25519SubStarts1 ++ curve25519SubStarts2 = List.range instructions.length := by
        decide +kernel
      have selected : i ∈ curve25519SubStarts0 ++ curve25519SubStarts1 ++ curve25519SubStarts2 := by
        rw [all]
        exact List.mem_range.mpr inside
      rcases List.mem_append.mp selected with first | last
      · rcases List.mem_append.mp first with a | b
        · exact curve25519SubDecodePart0 m profile _ a
        · exact curve25519SubDecodePart1 m profile _ b
      · exact curve25519SubDecodePart2 m profile _ last
    have valid : (instructions.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel
    obtain ⟨_, _, _, _, _, checked, _, _, allowed⟩ := scheduledSub call env.legacy
    have trace := ScheduledExecution.events_eq native checked
    have facts := ScheduledExecution.placement native call.code env.placement (by
      intro i hi
      have length : byteLength instructions = 200 := by decide +kernel
      exact call.codeHeld i (by omega)) env.executable (by
      intro e he access ha kind
      exact data_window_of_scope (allowed e (trace ▸ he) access ha) env.ram kind)
    exact ScheduledExecution.to_sail native facts valid certify env.board env.initial

namespace x25519_sub

def requirements : Stateless.Requirements := (sailTransfer .x25519).specification.requirements

theorem equal : Stateless.Equal requirements :=
  (sailTransfer .x25519).equal symbolicEqual (fun _ => ()) (fun run => run.1)

end x25519_sub

namespace ed25519_fe_sub

def requirements : Stateless.Requirements := (sailTransfer .ed25519).specification.requirements

theorem equal : Stateless.Equal requirements :=
  (sailTransfer .ed25519).equal symbolicEqual (fun _ => ()) (fun run => run.1)

end ed25519_fe_sub
end Crypto.Curve25519Sub.RISCV64
