import Proofs.SHA512.ARM64Effect
import Proofs.SHA512.InitIV
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.ARM64.ImportedABI
import Proofs.Poly1305.ARM64Scheduling
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.SHA512.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (routineImage Replay ScheduledExecution fragment_replay checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public_after_transfer nativeSaved)

def stateRegion (s : Arm64.State) : Region := ⟨buffer s, 200⟩
def writtenRegion (s : Arm64.State) : Region := regionSlice (stateRegion s) 0 72
def imageRegion (base : Address) : Region := ⟨base, 48⟩
def ivRegion (s : Arm64.State) : Region := ⟨pool s, 64⟩
def initImage (base : Address) : Arm64.Program := routineImage ARM64Code base

def initScope (base : Address) (s : Arm64.State) : BorrowScope where
  shared p := (imageRegion base).Contains p ∨ (ivRegion s).Contains p ∨
    ((stateRegion s).Contains p ∧ ¬(writtenRegion s).Contains p)
  exclusive p := (writtenRegion s).Contains p

structure Invocation (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = base
  code : (initImage base).CodeLoaded cpu.mem
  live : cpu.status = .Running
  stackAligned : cpu.spAligned = true
  stateAligned : (buffer cpu).toNat % 8 = 0
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  stateExtent : (stateRegion cpu).Valid
  codeExtent : (imageRegion base).Valid
  ivExtent : (ivRegion cpu).Valid
  stateImage : (stateRegion cpu).Disjoint (imageRegion base)
  stateIV : (stateRegion cpu).Disjoint (ivRegion cpu)
  stateAccess : ∀ p, (stateRegion cpu).Contains p → cpu.mem.canRead p 1 = true ∨ cpu.mem.canWrite p 1 = true
  writable : ∀ p, (writtenRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  ivReadable : ∀ p, (ivRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  ivBytes : ∀ i : Fin 64, cpu.mem.read8 (pool cpu + BitVec.ofNat 64 i.val) = ARM64IV[i.val]!.toBitVec
  permissions : ScopedPermissions (initScope base cpu) cpu.mem

def Invocation.Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (initScope base c.cpu) (fun _ => True)

@[simp] private theorem written_base (s : Arm64.State) : (writtenRegion s).base = buffer s := by
  simp [writtenRegion, regionSlice, stateRegion]

private theorem Invocation.writtenExtent {base : Address} (c : Invocation base) : (writtenRegion c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stateExtent (by change 0 + 72 ≤ 200; decide)

private theorem Invocation.inside {base : Address} (c : Invocation base) (p : Address)
    (h : (writtenRegion c.cpu).Contains p) : (stateRegion c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stateExtent (by change 0 + 72 ≤ 200; decide) p h

private theorem Invocation.operands {base : Address} (c : Invocation base) : Operands c.cpu := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h
    exact caller_region_read _ _ c.ivExtent c.ivReadable _ _ (by change 8 * i + 8 ≤ 64; omega)
  · intro i h
    simpa only [written_base] using (caller_region_write _ _ c.writtenExtent c.writable (8 * i) 8
      (by change 8 * i + 8 ≤ 72; omega))
  · intro i hi j
    let addr := pool c.cpu + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val
    have iv : (ivRegion c.cpu).Contains addr := by
      unfold addr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.ivExtent _ (by change 8 * i + j.val < 64; have := j.isLt; omega)
    have away := caller_outside_delta _ c.writtenExtent addr (fun written => c.stateIV addr ⟨c.inside addr written, iv⟩)
    simpa only [written_base, addr] using away

private theorem Invocation.readReference {base : Address} (c : Invocation base) (i : Fin 8) :
    readIV c.cpu i.val = derivedIV i :=
  read_iv _ _ c.ivBytes i

structure InitResult {base : Address} (c : Invocation base) (out : Arm64.State) : Prop where
  words : ∀ i : Fin 8, out.mem.read64 (buffer c.cpu + BitVec.ofNat 64 (8 * i.val)) = derivedIV i
  count : out.mem.read64 (buffer c.cpu + 64#64) = 0#64
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  unchanged : ∀ p, (initScope base c.cpu).protected p → ¬(writtenRegion c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem stateWordHeld {base : Address} (c : Invocation base) (i : Fin 9) (j : Fin 8) :
    (initScope base c.cpu).protected (buffer c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← written_base]
  exact caller_region_contains_offset _ c.writtenExtent _ (by change 8 * i.val + j.val < 72; have := i.isLt; have := j.isLt; omega)

attribute [local irreducible] armRun

set_option maxRecDepth 8192 in
private theorem scheduledInit {base : Address} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay (initImage base) c.cpu ARM64Ops events (armRun c.cpu) ∧
      ScheduledExecution (initImage base) env 0 c.cpu events out ∧
      events.length ≤ 12 ∧ InitResult c out ∧
      ∀ e ∈ events, CallAccess (initScope base c.cpu) (observedAccessEvent e) := by
  have result := arm_effect c.cpu c.operands
  have frame := arm_frame c.cpu
  have replay : ∃ events, Replay (initImage base) c.cpu ARM64Ops events (armRun c.cpu) :=
    by
      simpa only [armRun] using fragment_replay arm64_decode (by simpa using c.pc) c.code
        (by simpa only [armRun] using result.2.2.2.2.trans c.live)
  generalize armRun c.cpu = serial at replay result frame ⊢
  obtain ⟨events, path⟩ := replay
  obtain ⟨memory, status, returns, stack, live⟩ := result
  have allowed := checkStraightLine_permitted arm64_decode
  obtain ⟨out, scheduled, registers, cells⟩ := path.scheduled allowed env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  have reg (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) registers).symm
  have word (i : Fin 9) : out.mem.read64 (buffer c.cpu + BitVec.ofNat 64 (8 * i.val)) = outputWord c.cpu i.val := by
    have agree : out.mem.read64 (buffer c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        serial.mem.read64 (buffer c.cpu + BitVec.ofNat 64 (8 * i.val)) :=
      read64_eq_of_cells _ (fun j => (cells _ (stateWordHeld c i j)).symm)
    rw [agree, memory, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  refine ⟨out, events, path, scheduled, by rw [path.event_count]; decide +kernel,
    ⟨?_, ?_, (reg _).trans status, (congrArg Arm64.State.pc registers).symm.trans returns,
      (congrArg Arm64.State.status registers).symm.trans (live.trans c.live), ?_, ?_⟩,
    path.borrowed_accesses allowed c.permissions⟩
  · intro i
    exact (word ⟨i.val, by have := i.isLt; omega⟩).trans (by
      simp only [outputWord, if_pos i.isLt]
      exact c.readReference i)
  · exact word 8
  · refine ⟨?_, (congrArg Arm64.State.sp registers).symm.trans stack,
      (congrArg Arm64.State.vregs registers).symm.trans frame.vectors,
      (congrArg Arm64.State.fpsr registers).symm.trans frame.fpsr,
      (congrArg Arm64.State.tpidrEl0 registers).symm.trans frame.threadPointer⟩
    funext i
    unfold nonvolatile
    exact (reg _).trans (frame.regs _ (by simp [nativeSaved, BitVec.toNat_ofNat]; omega))
  · intro p held outside
    exact (cells p held).symm.trans (by
      rw [memory]
      apply writeWords_outside
      simpa only [written_base] using caller_outside_delta _ c.writtenExtent p outside)

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => initScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := InitResult
  stepBound := fun _ => 12
  scheduled := fun {base} c env events out => ScheduledExecution (initImage base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution (initImage base) env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := PublicRegisters [0#5, 30#5] a.cpu b.cpu

namespace sha512_init

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 8192 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduledInit call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduledInit a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduledInit b envB
    have shape : ARM64Ops = (.adr false .x9 0x878#64) :: ARM64Ops.drop 1 := by unfold ARM64Ops; rfl
    rw [shape] at runA runB
    have observed := (replay_public_after_transfer (outputs := [0#5, 9#5, 30#5])
      runA runB same (by decide +kernel) (by decide +kernel) (by decide +kernel)).1
    rw [← observed] at scheduledB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal
end sha512_init
end Crypto.SHA512.ARM64
