import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.RISCV64.Generated.SailPoly1305InitDecode
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.Poly1305.RISCV64InitPath
import Proofs.Poly1305.Key
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.Baseline
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (within_scope SailTransfer)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ChaCha20 (readBytes)

def stateRegion (s : CPU) : Region := ⟨statePtr s, 64⟩
def keyRegion (s : CPU) : Region := ⟨keyPtr s, 32⟩
def returnFetchSuffix : Array UInt8 := #[0x13, 0x00]

def initImageRegion (base : Addr) : Region := ⟨base, initSize + returnFetchSuffix.size⟩

def initScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (keyRegion s).Contains p ∨ (initImageRegion base).Contains p
  exclusive p := (stateRegion s).Contains p

structure InitInvocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  image : loaded initInstructions base cpu
  baseAligned : base.toNat % 2 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stateAligned : (statePtr cpu).toNat % 8 = 0
  stateExtent : (stateRegion cpu).Valid
  keyExtent : (keyRegion cpu).Valid
  imageExtent : (initImageRegion base).Valid
  stateKey : (stateRegion cpu).Disjoint (keyRegion cpu)
  stateImage : (stateRegion cpu).Disjoint (initImageRegion base)
  keyRead : ∀ p, (keyRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stateWrite : ∀ p, (stateRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  executable : cpu.mem.canExec base initSize = true
  suffix : ∀ j : Fin 2, cpu.mem.read8 (base + BitVec.ofNat 64 (initSize + j.val)) =
    returnFetchSuffix[j.val]!.toBitVec

structure InitInvocation.Environment {base : Addr} (call : InitInvocation base) where
  schedule : MemorySchedule (initScope base call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (initScope base call.cpu) (event tick s)

private theorem InitInvocation.grants {base : Addr} (call : InitInvocation base) : InitGrants base call.cpu := by
  refine ⟨call.baseAligned, initImage_size.symm ▸ call.executable, ?_, Nat.mod_one _, call.stateAligned, ?_⟩
  · simpa only [BitVec.add_zero] using caller_region_read _ _ call.keyExtent call.keyRead 0 32 (by change 0 + 32 ≤ 32; decide)
  · simpa only [BitVec.add_zero] using caller_region_write _ _ call.stateExtent call.stateWrite 0 64 (by change 0 + 64 ≤ 64; decide)

def stateLimb (s t : CPU) (i : Nat) : Word := t.mem.read64 (statePtr s + BitVec.ofNat 64 (8 * i))

private def preserved (r : Reg) : Prop :=
  r ≠ 0#5 ∧ r ≠ 5#5 ∧ r ≠ 10#5 ∧ r ≠ 12#5 ∧ r ≠ 13#5 ∧ r ≠ 14#5 ∧ r ≠ 15#5 ∧ r ≠ 31#5

structure InitResult {base : Addr} (call : InitInvocation base) (out : CPU) : Prop where
  limbs : ∀ i < 8, stateLimb call.cpu out i = initWord (readKeyWords call.cpu.mem (keyPtr call.cpu)) i
  clamped : packWords (stateLimb call.cpu out 3) (stateLimb call.cpu out 4) =
    EthLib.Cryptography.ChaCha20Poly1305.clampR (readBytes call.cpu.mem (keyPtr call.cpu) 32)
  addend : packWords (stateLimb call.cpu out 6) (stateLimb call.cpu out 7) =
    EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i : Fin 16 =>
      (readBytes call.cpu.mem (keyPtr call.cpu) 32)[16 + i.val]'(by omega))
  ethlib : InitializedEthLib (readBytes call.cpu.mem (keyPtr call.cpu) 32)
    (packWords (stateLimb call.cpu out 3) (stateLimb call.cpu out 4))
    (packWords (stateLimb call.cpu out 6) (stateLimb call.cpu out 7))
  status : out.reg 10#5 = 0#64
  serialMemory : (execute initProgram call.cpu).mem =
    initStateMemory call.cpu.mem (statePtr call.cpu) (readKeyWords call.cpu.mem (keyPtr call.cpu))
  returns : out.pc = call.cpu.reg 1#5
  abi : ∀ r, preserved r → out.reg r = call.cpu.reg r
  unchanged : ∀ p, (initScope base call.cpu).protected p → ¬(stateRegion call.cpu).Contains p →
    out.mem.cells p = call.cpu.mem.cells p

attribute [local irreducible] initProgram initInstructions

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem scheduled_init {base : Addr} (call : InitInvocation base) (env : call.Environment) :
    ∃ out events, Replay initInstructions base call.cpu initProgram events (execute initProgram call.cpu) ∧
      ScheduledExecution initInstructions base env.schedule 0 call.cpu initProgram events out ∧
      events.length ≤ initProgram.length ∧ InitResult call out ∧
      (∀ e ∈ events, ∀ a ∈ e, CallAccess (initScope base call.cpu) (memoryEvent a)) ∧
      (∀ e ∈ events, ∀ a ∈ e, CallAccess (initScope base call.cpu) (fetchMemoryEvent (fun _ => 4) a)) := by
  obtain ⟨events, replay⟩ := init_replay call.cpu call.pc call.image call.grants
  have length : Crypto.Keccak256.byteLength initInstructions = initSize := by decide +kernel
  have scopeCode (j : Nat) (hj : j < initSize + 2) :
      (initScope base call.cpu).protected (base + BitVec.ofNat 64 j) :=
    .inl (.inr (caller_region_contains_offset _ call.imageExtent j (by
      change j < initSize + returnFetchSuffix.size
      simpa only [returnFetchSuffix] using hj)))
  have owned := init_accesses replay call.pc call.grants call.image
    (scope := initScope base call.cpu) (fun j hj => scopeCode j (by omega))
    (fun j hj => .inl (.inl (caller_region_contains_offset _ call.keyExtent j hj)))
    (fun j hj => caller_region_contains_offset _ call.stateExtent j hj)
  have physical := init_physical_accesses replay call.pc call.grants call.image
    (scope := initScope base call.cpu) scopeCode
    (fun j hj => .inl (.inl (caller_region_contains_offset _ call.keyExtent j hj)))
    (fun j hj => caller_region_contains_offset _ call.stateExtent j hj)
  have code (i : Nat) (inside : i < Crypto.Keccak256.byteLength initInstructions) :
      (initScope base call.cpu).protected (base + BitVec.ofNat 64 i) := by
    exact scopeCode i (by rw [length] at inside; omega)
  obtain ⟨out, executed, same⟩ := replay.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e present a hit => within_scope (owned e present a hit)) code
  have serial := init_execution call.cpu
  dsimp only at serial
  let final := execute initProgram call.cpu
  have limb (i : Nat) (hi : i < 8) : stateLimb call.cpu out i = initWord (readKeyWords call.cpu.mem (keyPtr call.cpu)) i := by
    trans stateLimb call.cpu final i
    · apply read64_eq_of_cells
      intro k
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (same.memory _ (.inr (caller_region_contains_offset _ call.stateExtent _ (by
        change 8 * i + k.val < 64
        have := k.isLt
        omega)))).symm
    · change final.mem.read64 _ = _
      rw [serial.2]
      exact initStateMemory_limb _ _ _ i hi
  have clamped : packWords (stateLimb call.cpu out 3) (stateLimb call.cpu out 4) =
      EthLib.Cryptography.ChaCha20Poly1305.clampR (readBytes call.cpu.mem (keyPtr call.cpu) 32) := by
    rw [limb 3 (by decide), limb 4 (by decide)]
    exact readKeyWords_clamp _ _
  have addend : packWords (stateLimb call.cpu out 6) (stateLimb call.cpu out 7) =
      EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i : Fin 16 =>
        (readBytes call.cpu.mem (keyPtr call.cpu) 32)[16 + i.val]'(by omega)) := by
    rw [limb 6 (by decide), limb 7 (by decide)]
    exact readKeyWords_addend _ _
  have status : out.reg 10#5 = 0#64 :=
    (congrArg (fun regs => (CPU.mk out.pc regs out.mem).reg 10#5) same.registers).symm.trans (init_status _)
  refine ⟨out, events, replay, executed, replay.event_count.le,
    ⟨limb, clamped, addend, initialized_ethlib _ _ _ clamped addend, status, serial.2, ?_, ?_, ?_⟩, owned, physical⟩
  · exact same.pc.symm.trans (serial.1.trans (align_link _ call.returnAligned))
  · rintro r ⟨nonzero, h5, h10, h12, h13, h14, h15, h31⟩
    have contents : final.regs = out.regs := same.registers
    have registers : out.reg r = final.reg r := by simp [CPU.reg, contents]
    exact registers.trans (init_registers _ _ nonzero h5 h10 h12 h13 h14 h15 h31)
  · intro a held outside
    refine (same.memory _ held).symm.trans ?_
    rw [serial.2]
    exact initStateMemory_frame _ _ _ _ (caller_outside_delta _ call.stateExtent a outside)

def initSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := InitInvocation
  Environment := InitInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => initScope base c.cpu
  accesses := List.map (fetchMemoryEvent (fun _ => 4))
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := InitResult
  stepBound := fun _ => initProgram.length
  scheduled := fun {base} c env events out =>
    ScheduledExecution initInstructions base env.schedule 0 c.cpu initProgram events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution initInstructions base env.schedule 0 c.cpu initProgram events out ∧ cost = events.length
  samePublic a b := SameInitAddresses a.cpu b.cpu

namespace poly1305_init

def symbolicRequirements : Stateless.Requirements := initSpecification.requirements

theorem symbolicEqual : Stateless.Equal symbolicRequirements := by
  refine initSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled_init call env
    refine ⟨out, events, native, bound, result, ?_⟩
    intro e he access ha
    obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
    exact allowed.2 e he a member
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, serialA, actualA, _, _, _⟩ := scheduled_init a envA
    obtain ⟨outB, obsB, serialB, actualB, _, _, _⟩ := scheduled_init b envB
    rw [← init_public_trace serialA serialB same] at actualB
    exact ⟨outA, outB, obsA, obsA.length, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

/-- Live Sail machine and board constraints for each scheduled memory snapshot. -/
structure SailEnvironment {base : Addr} (call : InitInvocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ChunkCodePlacement initInstructions base call.cpu.mem
  ram : ∀ p, (initScope base call.cpu).protected p → RAMWindow p 1


def sailTransfer : SailTransfer initSpecification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path
    have certify (m : Machine) (idx : Nat) (profile : DecodeProfile m)
        (hi : idx < initInstructions.length) :
        ChunkImageDecodeAt polyInstruction decodeChunk initInstructions m idx := by
      apply poly1305initDecodeAtStarts m profile idx
      rw [← Option.some.inj poly1305initDecodeStartsComplete]
      exact List.mem_range.mpr hi
    have valid : (initInstructions.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
      decide +kernel
    obtain ⟨_, _, _, checked, _, _, allowed⟩ := scheduled_init call env.legacy
    have observed := ScheduledExecution.events_eq path checked
    have facts := ScheduledExecution.placement path call.image env.placement (by
      intro j hj
      have length : Crypto.Keccak256.byteLength initInstructions = initSize := by decide +kernel
      exact .inl (.inr (caller_region_contains_offset _ call.imageExtent j (by
        change j < initSize + returnFetchSuffix.size
        omega)))) (by
      intro tick cpu executable
      simp only [Arm64.Memory.canExec, Crypto.ARM64.Imported.allPerm_true_iff] at executable ⊢
      intro j inside
      have length : Crypto.Keccak256.byteLength initInstructions = initSize := by decide +kernel
      have owned : (initScope base call.cpu).protected (base + BitVec.ofNat 64 j) :=
        .inl (.inr (caller_region_contains_offset _ call.imageExtent j (by
          change j < initSize + returnFetchSuffix.size
          simpa [length, returnFetchSuffix] using inside)))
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

end poly1305_init
end Crypto.Poly1305.RISCV64
