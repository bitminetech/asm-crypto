import Proofs.P256PointAffine.ARMSavedFrame
import Proofs.P256PointAffine.ARMEnterPower
import Proofs.P256PointAffine.ARMPowerInvocation
import Proofs.BlsFp2SignBit.ARMRead
import Proofs.P256PointLoad.ARMBorrow

namespace Crypto.P256.PointAffine.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read caller_region_write InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (callerEnter)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.P256.ModPow.ARM64 (readable_block writable_block)

def inputBuffer (s : State) : Region := ⟨s.readReg64 .x1, 96⟩
def outputBuffer (s : State) : Region := ⟨s.readReg64 .x0, 64⟩
def stackBuffer (s : State) : Region := stackRegion s.sp 320
def modulusTable (base : BitVec 64) : Region := ⟨base + 0x5c8#64, 72⟩
def exponentTable (base : BitVec 64) : Region := ⟨base + 0x6f8#64, 32⟩

structure Invocation (base : BitVec 64) (s : State) : Prop where
  start : s.pc = base
  live : s.status = .Running
  stackAvailable : 320 ≤ s.sp.toNat
  stackAlignment : s.sp.toNat % 16 = 0
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  inputAlignment : (inputBuffer s).base.toNat % 8 = 0
  outputAlignment : (outputBuffer s).base.toNat % 8 = 0
  constantsAlignment : (modulusTable base).base.toNat % 8 = 0
  exponentAlignment : (exponentTable base).base.toNat % 8 = 0
  input : Readable s.mem (inputBuffer s)
  output : Writable s.mem (outputBuffer s)
  resultReadable : Readable s.mem (outputBuffer s)
  stackRead : Readable s.mem (stackBuffer s)
  stackWrite : Writable s.mem (stackBuffer s)
  table : Readable s.mem (modulusTable base)
  exponent : Readable s.mem (exponentTable base)
  stackInput : (stackBuffer s).Disjoint (inputBuffer s)
  stackOutput : (stackBuffer s).Disjoint (outputBuffer s)
  stackTable : (stackBuffer s).Disjoint (modulusTable base)
  stackExponent : (stackBuffer s).Disjoint (exponentTable base)
  outputTable : (outputBuffer s).Disjoint (modulusTable base)
  outputExponent : (outputBuffer s).Disjoint (exponentTable base)
  orderedReads : (regionSlice (outputBuffer s) 0 32).Disjoint (regionSlice (inputBuffer s) 32 32)
  powerCodeValid : (Crypto.P256.ModPow.ARM64.wrapperCode (powerBase base)).Valid
  multiplyCodeValid : (Crypto.P256.ModPow.ARM64.multiplierCode (powerBase base)).Valid
  stackPowerCode : (stackBuffer s).Disjoint (Crypto.P256.ModPow.ARM64.wrapperCode (powerBase base))
  stackMultiplyCode : (stackBuffer s).Disjoint (Crypto.P256.ModPow.ARM64.multiplierCode (powerBase base))
  loaded : ∀ routine, (imageAt base routine).CodeLoaded s.mem
  primeWord : (readLimbs s.mem (modulusTable base).base).value = prime
  inverseWord : (s.mem.read64 ((modulusTable base).base + 32#64)).toNat = 1
  oneWord : (readLimbs s.mem ((modulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  exponentWord : (readLimbs s.mem (exponentTable base).base).value = PointAffine.exponent
  canonical : ∀ i : Fin 3, (readLimbs s.mem ((inputBuffer s).base + BitVec.ofNat 64 (32 * i.val))).value < prime

theorem Invocation.save_writes {base : BitVec 64} {s : State} (c : Invocation base s) :
    ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  intro i
  have fits : 224 + 8 * i.val + 8 ≤ (stackBuffer s).bytes := by
    change _ ≤ 320
    omega
  have permission := caller_region_write _ _ c.stackWrite.valid c.stackWrite.write _ _ fits
  have addr : (stackBuffer s).base + BitVec.ofNat 64 (224 + 8 * i.val) =
      s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) := by
    simp only [stackBuffer, stackRegion, BitVec.ofNat_add, ← BitVec.add_assoc]
    congr 1
    bv_omega
  exact addr ▸ permission

theorem retains_readable {base : BitVec 64} {s t : State} {events}
    (run : LinkedExecution (imageAt base) s events t) (r : Region) (before : Readable s.mem r) :
    Readable t.mem r := by
  exact ⟨before.valid, fun p inside =>
    Crypto.BlsFp2SignBit.ARM64.keeps_readable run p 1 (before.read p inside)⟩

theorem retains_writable {base : BitVec 64} {s t : State} {events}
    (run : LinkedExecution (imageAt base) s events t) (r : Region) (before : Writable s.mem r) :
    Writable t.mem r := by
  exact ⟨before.valid, fun p inside =>
    (Crypto.BlsFp2SignBit.ARM64.keeps_writable run p 1).trans (before.write p inside)⟩

def seedFrame (s : State) : State := runDecoded initializeOne (openFrame s)

def powerEntry (s : State) : State := enteredPower (seedFrame s)

def entryEvents (s : State) : List InstructionObservation :=
  (decodedEvents (callerEnter 64 ++ savePointers) s ++ decodedEvents initializeOne (openFrame s)) ++
    powerEntryEvents (seedFrame s)

theorem Invocation.enter_power {base : BitVec 64} {s : State} (c : Invocation base s) :
    LinkedExecution (imageAt base) s (entryEvents s) (powerEntry s) ∧
      Opened (base := base) s (openFrame s) ∧ Seeded (openFrame s) (seedFrame s) ∧
      PowerEntry base (seedFrame s) (powerEntry s) := by
  have aligned := Crypto.P256.ModPow.ARM64.mask_aligned s.sp c.stackAlignment
  have saveAligned := Crypto.HMACSHA256.stackRegion_aligned s.sp 96 c.stackAlignment (by decide) (by have := c.stackAvailable; omega)
  obtain ⟨opening, a, opened, _, openingEvents⟩ := open_frame s c.start (c.loaded .wrapper) c.live (by simpa [Arm64.State.spAligned] using aligned)
    (Crypto.P256.ModPow.ARM64.mask_aligned _ saveAligned) c.save_writes
  have writable := retains_writable a (stackBuffer s) c.stackWrite
  have raw : WriteBlock (openFrame s).mem ((openFrame s).sp + 32#64) := by
    rw [opened.stack]
    have granted := writable_block (openFrame s).mem (stackBuffer s) 192 writable.valid writable.write (by change 192 + 32 ≤ 320; decide)
    have addr : s.sp - 160#64 + 32#64 = (stackBuffer s).base + BitVec.ofNat 64 192 := by
      unfold stackBuffer stackRegion
      bv_omega
    rwa [addr]
  have seeded : Seeded (openFrame s) (seedFrame s) := initialize_one (openFrame s) raw
  obtain ⟨seedTrace, seed⟩ := Crypto.Poly1305.ARM64.fragment_replay frame_checked.2.1 opened.pc
    (a.keeps_code (c.loaded .wrapper)) (seeded.live.trans opened.status)
  have b : LinkedExecution (imageAt base) (openFrame s) seedTrace (seedFrame s) :=
    Crypto.ARM64.Linked.replay_linked (imageAt := imageAt base) (routine := Image.wrapper) seed
      (Crypto.Poly1305.ARM64.checkStraightLine_permitted frame_checked.2.1)
  have next : (seedFrame s).pc = base + 60#64 := by rw [seeded.pc, opened.pc, BitVec.add_assoc]; rfl
  obtain ⟨path, entered⟩ := PointAffine.ARM64.enter_power (seedFrame s) next
    (seeded.live.trans opened.status) (b.keeps_code (a.keeps_code (c.loaded .wrapper)))
  have entryPath := (a.append b).append path
  rw [openingEvents, seed.decoded_events] at entryPath
  exact ⟨entryPath, opened, seeded, entered⟩

end Crypto.P256.PointAffine.ARM64
