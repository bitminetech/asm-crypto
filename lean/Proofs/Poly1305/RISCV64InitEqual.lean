import Proofs.Poly1305.RISCV64InitPath
import Proofs.Poly1305.Key
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ChaCha20 (readBytes)

def stateRegion (s : CPU) : Region := ⟨statePtr s, 64⟩
def keyRegion (s : CPU) : Region := ⟨keyPtr s, 32⟩
def initImageRegion (base : Addr) : Region := ⟨base, initSize⟩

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
  permissions : ScopedPermissions (initScope base cpu) cpu.mem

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
  r ≠ 0#5 ∧ r ≠ 5#5 ∧ r ≠ 12#5 ∧ r ≠ 13#5 ∧ r ≠ 14#5 ∧ r ≠ 15#5 ∧ r ≠ 31#5

structure InitResult {base : Addr} (call : InitInvocation base) (out : CPU) : Prop where
  limbs : ∀ i < 8, stateLimb call.cpu out i = initWord (readKeyWords call.cpu.mem (keyPtr call.cpu)) i
  clamped : packWords (stateLimb call.cpu out 3) (stateLimb call.cpu out 4) =
    EthLib.Cryptography.ChaCha20Poly1305.clampR (readBytes call.cpu.mem (keyPtr call.cpu) 32)
  addend : packWords (stateLimb call.cpu out 6) (stateLimb call.cpu out 7) =
    EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i : Fin 16 =>
      (readBytes call.cpu.mem (keyPtr call.cpu) 32)[16 + i.val]'(by omega))
  returns : out.pc = call.cpu.reg 1#5
  abi : ∀ r, preserved r → out.reg r = call.cpu.reg r
  unchanged : ∀ p, (initScope base call.cpu).protected p → ¬(stateRegion call.cpu).Contains p →
    out.mem.cells p = call.cpu.mem.cells p

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5700000 in
private theorem scheduled_init {base : Addr} (call : InitInvocation base) (env : call.Environment) :
    ∃ out events, Replay initInstructions base call.cpu initProgram events (execute initProgram call.cpu) ∧
      ScheduledExecution initInstructions base env.schedule 0 call.cpu initProgram events out ∧
      events.length ≤ initProgram.length ∧ InitResult call out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (initScope base call.cpu) (memoryEvent a) := by
  obtain ⟨events, replay⟩ := init_replay call.cpu call.pc call.image call.grants
  have owned := replay.borrowed_accesses call.permissions
  have code (i : Nat) (inside : i < Crypto.Keccak256.byteLength initInstructions) :
      (initScope base call.cpu).protected (base + BitVec.ofNat 64 i) := by
    have length : Crypto.Keccak256.byteLength initInstructions = initSize := by decide +kernel
    exact .inl (.inr (caller_region_contains_offset _ call.imageExtent i (by change i < initSize; rwa [← length])))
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
  refine ⟨out, events, replay, executed, replay.event_count.le, ⟨limb, ?_, ?_, ?_, ?_, ?_⟩, owned⟩
  · rw [limb 3 (by decide), limb 4 (by decide)]
    exact readKeyWords_clamp _ _
  · rw [limb 6 (by decide), limb 7 (by decide)]
    exact readKeyWords_addend _ _
  · exact same.pc.symm.trans (serial.1.trans (align_link _ call.returnAligned))
  · rintro r ⟨nonzero, h5, h12, h13, h14, h15, h31⟩
    have contents : final.regs = out.regs := same.registers
    have registers : out.reg r = final.reg r := by simp [CPU.reg, contents]
    exact registers.trans (init_registers _ _ nonzero h5 h12 h13 h14 h15 h31)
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
  accesses := List.map memoryEvent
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

def requirements : Stateless.Requirements := initSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine initSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled_init call env
    refine ⟨out, events, native, bound, result, ?_⟩
    intro e he access ha
    obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
    exact allowed e he a member
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, serialA, actualA, _, _, _⟩ := scheduled_init a envA
    obtain ⟨outB, obsB, serialB, actualB, _, _, _⟩ := scheduled_init b envB
    rw [← init_public_trace serialA serialB same] at actualB
    exact ⟨outA, outB, obsA, obsA.length, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

end poly1305_init
end Crypto.Poly1305.RISCV64
