import Proofs.Poly1305.EmitReference
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.RISCV64.Generated.SailPoly1305EmitDecode
import Proofs.Poly1305.RISCV64EmitPath
import Proofs.Poly1305.Tag
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.Baseline
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (SailTransfer)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords)
open Crypto.ChaCha20 (readBytes)

def emitStateRegion (s : CPU) : Region := ⟨emitImage.source s, 64⟩
def tagRegion (s : CPU) : Region := ⟨emitImage.target s, 16⟩
def emitReturnFetchSuffix : Array UInt8 := #[0x13, 0x00]

def emitImageRegion (base : Addr) : Region := ⟨base, emitSize + emitReturnFetchSuffix.size⟩

def emitScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (emitStateRegion s).Contains p ∨ (emitImageRegion base).Contains p
  exclusive p := (tagRegion s).Contains p

structure EmitInvocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  image : loaded emitInstructions base cpu
  baseAligned : base.toNat % 2 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stateAligned : (emitImage.source cpu).toNat % 8 = 0
  tagAligned : (emitImage.target cpu).toNat % 8 = 0
  stateExtent : (emitStateRegion cpu).Valid
  tagExtent : (tagRegion cpu).Valid
  imageExtent : (emitImageRegion base).Valid
  tagState : (tagRegion cpu).Disjoint (emitStateRegion cpu)
  tagImage : (tagRegion cpu).Disjoint (emitImageRegion base)
  stateRead : ∀ p, (emitStateRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  tagWrite : ∀ p, (tagRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  executable : cpu.mem.canExec base emitImage.size = true
  reduced : stateAccumulator cpu.mem (emitImage.source cpu) < 2 * modulus
  suffix : ∀ j : Fin 2, cpu.mem.read8 (base + BitVec.ofNat 64 (emitSize + j.val)) =
    emitReturnFetchSuffix[j.val]!.toBitVec

structure EmitInvocation.Environment {base : Addr} (call : EmitInvocation base) where
  schedule : MemorySchedule (emitScope base call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (emitScope base call.cpu) (event tick s)

private theorem EmitInvocation.grants {base : Addr} (call : EmitInvocation base) : LeafGrants emitImage base call.cpu := by
  refine ⟨call.baseAligned, call.executable, ?_, call.stateAligned, call.tagAligned, ?_⟩
  · simpa only [BitVec.add_zero] using caller_region_read _ _ call.stateExtent call.stateRead 0 64 (by change 0 + 64 ≤ 64; decide)
  · simpa only [BitVec.add_zero] using caller_region_write _ _ call.tagExtent call.tagWrite 0 16 (by change 0 + 16 ≤ 16; decide)

def clobbered : List Reg := [5#5, 6#5, 7#5, 10#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]

structure EmitResult {base : Addr} (call : EmitInvocation base) (out : CPU) : Prop where
  tag : EmitTagMatches call.cpu.mem (emitImage.source call.cpu)
    (readBytes out.mem (emitImage.target call.cpu) 16)
  status : out.reg 10#5 = 0#64
  serialMemory : (execute emitProgram call.cpu).mem =
    (call.cpu.mem.write64 (emitImage.target call.cpu) (tagWords call.cpu.mem (emitImage.source call.cpu)).1).write64
      (emitImage.target call.cpu + 8#64) (tagWords call.cpu.mem (emitImage.source call.cpu)).2
  returns : out.pc = call.cpu.reg 1#5
  abi : ∀ r, r ∉ clobbered → out.reg r = call.cpu.reg r
  unchanged : ∀ p, (emitScope base call.cpu).protected p → ¬(tagRegion call.cpu).Contains p →
    out.mem.cells p = call.cpu.mem.cells p

theorem emitClobbers_checked : emitProgram.all (fun op =>
    match op.target with | none => true | some r => clobbered.contains r) = true := by decide +kernel

private theorem emit_step_count : emitProgram.length = 27 := by decide +kernel

section
attribute [local irreducible] emitProgram emitBody emitSuffix emitInstructions

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6700000 in
private theorem scheduled_emit {base : Addr} (call : EmitInvocation base) (env : call.Environment) :
    ∃ out events, Replay emitInstructions base call.cpu emitProgram events (execute emitProgram call.cpu) ∧
      ScheduledExecution emitInstructions base env.schedule 0 call.cpu emitProgram events out ∧
      events.length ≤ 27 ∧ EmitResult call out ∧
      (∀ e ∈ events, ∀ a ∈ e, CallAccess (emitScope base call.cpu) (memoryEvent a)) ∧
      (∀ e ∈ events, ∀ a ∈ e, CallAccess (emitScope base call.cpu) (fetchMemoryEvent (fun _ => 4) a)) := by
  obtain ⟨events, replay⟩ := emit_replay call.cpu call.pc call.image call.grants
  have length : Crypto.Keccak256.byteLength emitInstructions = emitSize := emitImage_size
  have scopeCode (j : Nat) (hj : j < emitSize + 2) :
      (emitScope base call.cpu).protected (base + BitVec.ofNat 64 j) :=
    .inl (.inr (caller_region_contains_offset _ call.imageExtent j (by
      change j < emitSize + emitReturnFetchSuffix.size
      simpa only [emitReturnFetchSuffix] using hj)))
  have owned := emit_accesses replay call.pc call.grants call.image
    (scope := emitScope base call.cpu) (fun j hj => scopeCode j (by omega))
    (fun j hj => .inl (.inl (caller_region_contains_offset _ call.stateExtent j hj)))
    (fun j hj => caller_region_contains_offset _ call.tagExtent j hj)
  have physical := emit_physical_accesses replay call.pc call.grants call.image
    (scope := emitScope base call.cpu) scopeCode
    (fun j hj => .inl (.inl (caller_region_contains_offset _ call.stateExtent j hj)))
    (fun j hj => caller_region_contains_offset _ call.tagExtent j hj)
  have code (i : Nat) (inside : i < Crypto.Keccak256.byteLength emitInstructions) :
      (emitScope base call.cpu).protected (base + BitVec.ofNat 64 i) := by
    exact scopeCode i (by rw [length] at inside; omega)
  obtain ⟨out, executed, same⟩ := replay.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e present a hit => within_scope (owned e present a hit)) code
  have serial := emit_serial call.cpu
  dsimp only at serial
  let final := execute emitProgram call.cpu
  let p := emitImage.target call.cpu
  let words := tagWords call.cpu.mem (emitImage.source call.cpu)
  let digit : Nat → Word := fun i => if i = 0 then words.1 else words.2
  have memory : final.mem = writeWords call.cpu.mem p digit 2 := by
    rw [serial.1]
    simp only [writeWords, digit, p, emitImage, LeafImage.target, words, Nat.reduceMul, if_pos rfl,
      if_neg (by decide : ¬1 = 0), BitVec.add_zero]
    rfl
  have readback (i : Nat) (hi : i < 2) : out.mem.read64 (p + BitVec.ofNat 64 (8 * i)) = digit i := by
    trans final.mem.read64 (p + BitVec.ofNat 64 (8 * i))
    · apply read64_eq_of_cells
      intro k
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (same.memory _ (.inr (caller_region_contains_offset _ call.tagExtent _ (by
        change 8 * i + k.val < 16
        have := k.isLt
        omega)))).symm
    · rw [memory]
      exact Crypto.HMACSHA256.ARM64.writeWords_word _ _ _ 2 i hi (by decide)
  have low : out.mem.read64 p = words.1 := by simpa [digit] using readback 0 (by decide)
  have high := readback 1 (by decide)
  change out.mem.read64 (p + 8#64) = words.2 at high
  have status : out.reg 10#5 = 0#64 :=
    (congrArg (fun regs => (CPU.mk out.pc regs out.mem).reg 10#5) same.registers).symm.trans (emit_status _)
  refine ⟨out, events, replay, executed, by rw [replay.event_count, emit_step_count],
    ⟨emit_tag_matches (tag_reference _ _ _ _ low high call.reduced), status, serial.1,
      same.pc.symm.trans (serial.2.trans (align_link _ call.returnAligned)), ?_, ?_⟩, owned, physical⟩
  · intro r preserved
    have contents : final.regs = out.regs := same.registers
    have registers : out.reg r = final.reg r := by simp [CPU.reg, contents]
    apply registers.trans (replay.keeps_register r ?_)
    intro op present eq
    have allowed := List.all_eq_true.mp emitClobbers_checked op present
    rw [eq] at allowed
    exact preserved (List.contains_iff_mem.mp allowed)
  · intro p held outside
    refine (same.memory _ held).symm.trans ?_
    rw [memory]
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 2 p
      (caller_outside_delta _ call.tagExtent p outside)

end

def emitSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := EmitInvocation
  Environment := EmitInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => emitScope base c.cpu
  accesses := List.map (fetchMemoryEvent (fun _ => 4))
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := EmitResult
  stepBound := fun _ => 27
  scheduled := fun {base} c env events out => ScheduledExecution emitInstructions base env.schedule 0 c.cpu emitProgram events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution emitInstructions base env.schedule 0 c.cpu emitProgram events out ∧ cost = events.length
  samePublic a b := SameLeafAddresses emitImage a.cpu b.cpu

namespace poly1305_emit

def symbolicRequirements : Stateless.Requirements := emitSpecification.requirements

theorem symbolicEqual : Stateless.Equal symbolicRequirements := by
  refine emitSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, _, allowed⟩ := scheduled_emit call env
    refine ⟨out, events, native, bound, result, ?_⟩
    intro e he access ha
    obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
    exact allowed e he a member
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, serialA, actualA, _, _, _⟩ := scheduled_emit a envA
    obtain ⟨outB, obsB, serialB, actualB, _, _, _⟩ := scheduled_emit b envB
    rw [← emit_public_trace serialA serialB same] at actualB
    exact ⟨outA, outB, obsA, obsA.length, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

/-- Live Sail machine and board constraints for each scheduled memory snapshot. -/
structure SailEnvironment {base : Addr} (call : EmitInvocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ChunkCodePlacement emitInstructions base call.cpu.mem
  ram : ∀ p, (emitScope base call.cpu).protected p → RAMWindow p 1


def sailTransfer : SailTransfer emitSpecification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path
    have certify (m : Machine) (idx : Nat) (profile : DecodeProfile m)
        (hi : idx < emitInstructions.length) :
        ChunkImageDecodeAt polyInstruction decodeChunk emitInstructions m idx := by
      apply poly1305emitDecodeAtStarts m profile idx
      rw [← Option.some.inj poly1305emitDecodeStartsComplete]
      exact List.mem_range.mpr hi
    have valid : (emitInstructions.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
      decide +kernel
    obtain ⟨_, _, _, checked, _, _, allowed⟩ := scheduled_emit call env.legacy
    have observed := ScheduledExecution.events_eq path checked
    have facts := ScheduledExecution.placement path call.image env.placement (by
      intro j hj
      have length : Crypto.Keccak256.byteLength emitInstructions = emitSize := by decide +kernel
      exact .inl (.inr (caller_region_contains_offset _ call.imageExtent j (by
        change j < emitSize + emitReturnFetchSuffix.size
        omega)))) (by
      intro tick cpu executable
      simp only [Arm64.Memory.canExec, Crypto.ARM64.Imported.allPerm_true_iff] at executable ⊢
      intro j inside
      have length : Crypto.Keccak256.byteLength emitInstructions = emitSize := by decide +kernel
      have owned : (emitScope base call.cpu).protected (base + BitVec.ofNat 64 j) :=
        .inl (.inr (caller_region_contains_offset _ call.imageExtent j (by
          change j < emitSize + emitReturnFetchSuffix.size
          simpa [length, emitReturnFetchSuffix] using inside)))
      unfold Arm64.Memory.perm
      rw [← env.legacy.schedule.preserves tick cpu _ owned]
      exact executable j inside) (by
      intro e he a ha kind
      exact data_window_of_scope (allowed.1 e (observed ▸ he) a ha) env.ram kind)
    obtain ⟨actual, run, final, system⟩ :=
      ScheduledExecution.to_sail path facts valid certify env.board env.initial
    exact ⟨actual, run, final, system⟩

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal symbolicEqual (fun _ => ()) (fun timed => timed.1)

#print axioms equal

end poly1305_emit
end Crypto.Poly1305.RISCV64
