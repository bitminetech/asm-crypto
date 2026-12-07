import Proofs.P256PointLoad.ARMResources
import Proofs.P256PointLoad.ARMDecision
import Proofs.P256PointLoad.ARMStage
import Proofs.P256PointLoad.WordMemory
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.Baseline (BorrowScope Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned
  regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions frameMem writeWords_canRead writeWords_canWrite)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def inputAt (s : State) : Region := ⟨s.readReg64 .x0, 65⟩

def outputAt (s : State) : Region := ⟨s.readReg64 .x1, 96⟩

def stackAt (s : State) : Region := stackRegion s.sp 224

def tableAt (base : BitVec 64) : Region := ⟨base + 0x1148#64, 304⟩

def codeAt (base : BitVec 64) : List Region :=
  [⟨base, 500⟩, ⟨base + childOffset .mul, 872⟩, ⟨base + childOffset .add, 92⟩,
   ⟨base + childOffset .sub, 88⟩]

def protectedInputs (base : BitVec 64) (s : State) : List Region := inputAt s :: tableAt base :: codeAt base

def borrowScope (base : BitVec 64) (s : State) : BorrowScope where
  shared p := ∃ region ∈ protectedInputs base s, region.Contains p
  exclusive p := (stackAt s).Contains p ∨ (outputAt s).Contains p

structure Invocation (base : BitVec 64) where
  cpu : State
  entry : cpu.pc = base
  live : cpu.status = .Running
  callerCode : (codeImage base).CodeLoaded cpu.mem
  calleeCode : ∀ operation, (fieldImage base operation).CodeLoaded cpu.mem
  permissions : ScopedPermissions (borrowScope base cpu) cpu.mem
  stackReserved : 224 ≤ cpu.sp.toNat
  stackAligned : cpu.sp.toNat % 16 = 0
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : (inputAt cpu).base.toNat % 8 = 0
  outputAligned : (outputAt cpu).base.toNat % 8 = 0
  input : Readable cpu.mem (inputAt cpu)
  targets : Writable cpu.mem (outputAt cpu)
  targetReads : Readable cpu.mem (outputAt cpu)
  localReads : Readable cpu.mem (stackAt cpu)
  localWrites : Writable cpu.mem (stackAt cpu)
  constants : Readable cpu.mem (tableAt base)
  stackOutput : (stackAt cpu).Disjoint (outputAt cpu)
  stackShared : ∀ r ∈ protectedInputs base cpu, (stackAt cpu).Disjoint r
  outputShared : ∀ r ∈ protectedInputs base cpu, (outputAt cpu).Disjoint r
  prime : Crypto.P256.ModAdd.ARM64.readLimbs cpu.mem (tableAt base).base = primeWords
  inverse : cpu.mem.read64 ((tableAt base).base + 32#64) = 1#64
  one : Crypto.P256.ModAdd.ARM64.readLimbs cpu.mem ((tableAt base).base + 40#64) = oneWords
  encoding : Crypto.P256.ModAdd.ARM64.readLimbs cpu.mem ((tableAt base).base + 72#64) = encodingWords
  coefficient : Crypto.P256.ModAdd.ARM64.readLimbs cpu.mem ((tableAt base).base + 272#64) = coefficientWords

def Invocation.Environment {base : BitVec 64} (c : Invocation base) :=
  Crypto.ARM64.Imported.BorrowEnvironment (borrowScope base c.cpu) (fun _ => True)

private theorem saved_slice (s : State) : savedRegion s = regionSlice (stackAt s) 128 96 := by
  rw [stackAt, stackRegion_slice _ _ _ _ (by decide)]
  rfl

private theorem save_offset (s : State) (i : Fin 12) :
    s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) = (stackAt s).base + BitVec.ofNat 64 (128 + 8 * i.val) := by
  simp only [stackAt, stackRegion, BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [← BitVec.add_assoc (-224#64) 128#64, show -224#64 + 128#64 = -96#64 from rfl]

theorem invocation_entry {base : BitVec 64} (c : Invocation base) : EntryMemory c.cpu := by
  have isAligned : c.cpu.sp &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    have mask : (15#64).toNat = 2 ^ 4 - 1 := by decide
    rw [mask, Nat.and_two_pow_sub_one_eq_mod, c.stackAligned]
    rfl
  have savesAlignedNat : (c.cpu.sp - 96#64).toNat % 16 = 0 :=
    stackRegion_aligned c.cpu.sp 96 c.stackAligned (by decide) (by have := c.stackReserved; omega)
  have saveAlign : (c.cpu.sp - 96#64) &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    have mask : (15#64).toNat = 2 ^ 4 - 1 := by decide
    rw [mask, Nat.and_two_pow_sub_one_eq_mod, savesAlignedNat]
    rfl
  refine ⟨?_, saveAlign, ?_, ?_⟩
  · change (c.cpu.sp &&& 15#64 == 0#64) = true
    rw [isAligned]
    rfl
  · intro i
    rw [save_offset]
    exact caller_region_write _ _ c.localWrites.valid c.localWrites.write _ 8 (by
      have := i.isLt
      change 128 + 8 * i.val + 8 ≤ 224
      omega)
  · simpa [inputAt] using caller_region_read _ _ c.input.valid c.input.read 0 1 (by change 0 + 1 ≤ 65; decide)

theorem invocation_tag_memory {base : BitVec 64} (c : Invocation base) : TagRejectMemory c.cpu := by
  refine ⟨invocation_entry c, ?_, ?_, ?_⟩
  · rw [saved_slice]
    exact regionSlice_valid _ 128 96 c.localReads.valid (by change 128 + 96 ≤ 224; decide)
  · intro p inside
    rw [saved_slice] at inside
    exact c.localReads.read p (regionSlice_inside _ 128 96 c.localReads.valid
      (by change 128 + 96 ≤ 224; decide) p inside)
  · intro inside
    rw [saved_slice] at inside
    have stack := regionSlice_inside _ 128 96 c.localReads.valid (by change 128 + 96 ≤ 224; decide) _ inside
    have key := caller_region_contains_offset _ c.input.valid 0 (by change 0 < 65; decide)
    have tag : (inputAt c.cpu).Contains (c.cpu.readReg64 .x0) := by simpa [inputAt] using key
    exact c.stackShared (inputAt c.cpu) (by simp [protectedInputs]) _ ⟨stack, tag⟩

end Crypto.P256.PointLoad.ARM64
