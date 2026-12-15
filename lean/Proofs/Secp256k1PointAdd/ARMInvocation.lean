import Proofs.Secp256k1PointAdd.ARMWorkspace
import Proofs.BlsFp2SignBit.ARMRead

namespace Crypto.Secp256k1.PointAdd.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)

set_option maxRecDepth 17000
set_option maxHeartbeats 8000000

def inputBuffer (s : State) : Region := ⟨s.readReg64 .x0, 96⟩
def secondBuffer (s : State) : Region := ⟨s.readReg64 .x1, 96⟩

def coordinateBuffer (s : State) (i : Fin 6) : Region :=
  if i.val < 3 then inputBuffer s else secondBuffer s

def outputBuffer (s : State) : Region := ⟨s.readReg64 .x2, 96⟩
def stackBuffer (s : State) : Region := ⟨s.sp - 544#64, 544⟩
def literals (base : BitVec 64) : Region := ⟨base + 0xbe0#64, 304⟩
def saveArea (s : State) : Region := regionSlice (stackBuffer s) 448 96

structure Invocation (base : BitVec 64) (s : State) : Prop where
  start : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  saveAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  input : Readable s.mem (inputBuffer s)
  second : Readable s.mem (secondBuffer s)
  output : Writable s.mem (outputBuffer s)
  stackRead : Readable s.mem (stackBuffer s)
  stackWrite : Writable s.mem (stackBuffer s)
  table : Readable s.mem (literals base)
  inputAligned : (inputBuffer s).base.toNat % 8 = 0
  secondAligned : (secondBuffer s).base.toNat % 8 = 0
  outputAligned : (outputBuffer s).base.toNat % 8 = 0
  separate : (outputBuffer s).Disjoint (inputBuffer s)
  separateSecond : (outputBuffer s).Disjoint (secondBuffer s)
  stackInput : (stackBuffer s).Disjoint (inputBuffer s)
  stackSecond : (stackBuffer s).Disjoint (secondBuffer s)
  stackOutput : (stackBuffer s).Disjoint (outputBuffer s)
  stackTable : (stackBuffer s).Disjoint (literals base)
  outputTable : (outputBuffer s).Disjoint (literals base)
  loaded : ∀ routine, (imageAt base routine).CodeLoaded s.mem
  primeWord : (readLimbs s.mem (literals base).base).value = prime
  inverseWord : (s.mem.read64 ((literals base).base + 32#64)).toNat = 0xd838091dd2253531
  coefficientWord : (readLimbs s.mem ((literals base).base + 272#64)).value = coefficient.raw.val

theorem read_block (m : Memory) (b : Region) (grant : Readable m b)
    (offset : Nat) (fits : offset + 32 ≤ b.bytes) : ReadBlock m (b.base + BitVec.ofNat 64 offset) := by
  have word (i : Nat) (within : i + 8 ≤ 32) :=
    caller_region_read m b grant.valid grant.read (offset + i) 8 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero] using word 0 (by decide)
  · simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using word 8 (by decide)
  · simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using word 16 (by decide)
  · simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using word 24 (by decide)

theorem write_block (m : Memory) (b : Region) (grant : Writable m b)
    (offset : Nat) (fits : offset + 32 ≤ b.bytes) : WriteBlock m (b.base + BitVec.ofNat 64 offset) := by
  have word (i : Nat) (within : i + 8 ≤ 32) :=
    caller_region_write m b grant.valid grant.write (offset + i) 8 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero] using word 0 (by decide)
  · simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using word 8 (by decide)
  · simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using word 16 (by decide)
  · simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using word 24 (by decide)

theorem writable_save {base : BitVec 64} {s : State} (c : Invocation base s) :
    ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  intro i
  have fits : 448 + 8 * i.val + 8 ≤ (stackBuffer s).bytes := by
    change _ ≤ 544
    omega
  have permission := caller_region_write _ _ c.stackWrite.valid c.stackWrite.write _ _ fits
  have addr : (stackBuffer s).base + BitVec.ofNat 64 (448 + 8 * i.val) =
      s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) := by
    simp only [stackBuffer, BitVec.ofNat_add, ← BitVec.add_assoc]
    congr 1
    bv_omega
  exact addr ▸ permission

theorem retains_readable {base : BitVec 64} {s t : State} {events}
    (run : LinkedExecution (imageAt base) s events t) (b : Region) (before : Readable s.mem b) :
    Readable t.mem b := by
  exact ⟨before.valid, fun p inside =>
    Crypto.BlsFp2SignBit.ARM64.keeps_readable run p 1 (before.read p inside)⟩

theorem retains_writable {base : BitVec 64} {s t : State} {events}
    (run : LinkedExecution (imageAt base) s events t) (b : Region) (before : Writable s.mem b) :
    Writable t.mem b := by
  exact ⟨before.valid, fun p inside =>
    (Crypto.BlsFp2SignBit.ARM64.keeps_writable run p 1).trans (before.write p inside)⟩

end Crypto.Secp256k1.PointAdd.ARM64
