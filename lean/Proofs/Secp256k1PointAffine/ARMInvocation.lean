import Proofs.Secp256k1PointAffine.ARMSavedFrame
import Proofs.Secp256k1PointAffine.ARMEnterPower
import Proofs.Secp256k1PointAffine.ARMPowerInvocation
import Proofs.P256PointLoad.ARMBorrow

namespace Crypto.Secp256k1.PointAffine.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read caller_region_write InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.Secp256k1.ModPow.ARM64 (readable_block writable_block)

def inputBuffer (s : State) : Region := ⟨s.readReg64 .x0, 96⟩
def outputBuffer (s : State) : Region := ⟨s.readReg64 .x1, 64⟩
def stackBuffer (s : State) : Region := stackRegion s.sp 336
def modulusTable (base : BitVec 64) : Region := ⟨base + 0x5d0#64, 104⟩
def exponentTable (base : BitVec 64) : Region := ⟨base + 0x720#64, 32⟩

structure Invocation (base : BitVec 64) (s : State) : Prop where
  start : s.pc = base
  live : s.status = .Running
  stackAvailable : 336 ≤ s.sp.toNat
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
  separated : (outputBuffer s).Disjoint (inputBuffer s)
  powerCodeValid : (Crypto.Secp256k1.ModPow.ARM64.wrapperCode (powerBase base)).Valid
  multiplyCodeValid : (Crypto.Secp256k1.ModPow.ARM64.multiplierCode (powerBase base)).Valid
  stackPowerCode : (stackBuffer s).Disjoint (Crypto.Secp256k1.ModPow.ARM64.wrapperCode (powerBase base))
  stackMultiplyCode : (stackBuffer s).Disjoint (Crypto.Secp256k1.ModPow.ARM64.multiplierCode (powerBase base))
  loaded : ∀ routine, (imageAt base routine).CodeLoaded s.mem
  primeWord : (readLimbs s.mem (modulusTable base).base).value = prime
  inverseWord : (s.mem.read64 ((modulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  oneWord : (readLimbs s.mem ((modulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  exponentWord : (readLimbs s.mem (exponentTable base).base).value = PointAffine.exponent
  canonical : ∀ i : Fin 3, (readLimbs s.mem ((inputBuffer s).base + BitVec.ofNat 64 (32 * i.val))).value < prime

theorem Invocation.save_writes {base : BitVec 64} {s : State} (c : Invocation base s) :
    ∀ i : Fin 6, s.mem.canWrite (s.sp - 48#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  intro i
  have fits : 288 + 8 * i.val + 8 ≤ (stackBuffer s).bytes := by
    change _ ≤ 336
    omega
  have permission := caller_region_write _ _ c.stackWrite.valid c.stackWrite.write _ _ fits
  have addr : (stackBuffer s).base + BitVec.ofNat 64 (288 + 8 * i.val) =
      s.sp - 48#64 + BitVec.ofNat 64 (8 * i.val) := by
    simp only [stackBuffer, stackRegion, BitVec.ofNat_add, ← BitVec.add_assoc]
    congr 1
    bv_omega
  exact addr ▸ permission

namespace Access

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation)
open Crypto.Poly1305.ARM64 (localInstruction extraScalar)
open Crypto.ChaCha20.ARM64 (execute)

private theorem write_preserves_read (m : Arm64.Memory) (size : Arm64.MemWidth) (a w p : BitVec 64) (n : Nat)
    (allowed : m.canRead p n = true) : (m.writeSized size a w).canRead p n = true := by
  cases size
  case B8 => exact canRead_write8 _ _ _ _ _ allowed
  case H16 =>
    unfold Arm64.Memory.writeSized Arm64.Memory.write16
    exact canRead_write8 _ _ _ _ _ (canRead_write8 _ _ _ _ _ allowed)
  case W32 => exact canRead_write32 _ _ _ _ _ allowed
  case X64 => exact canRead_write64 _ _ _ _ _ allowed

private theorem local_can_read (s : State) (i : Instr) (allowed : localInstruction i = true)
    (p : BitVec 64) (n : Nat) (old : s.mem.canRead p n = true) : (execute i s).mem.canRead p n = true := by
  cases i <;> simp only [localInstruction, permittedInstruction, extraScalar, Bool.or_self, Bool.false_eq_true] at allowed
  case str size src address =>
    simp only [execute, Arm64.execInstWithSvc, Arm64.execStr]
    repeat' split
    all_goals simp only [mem_advance, locality_mem_writeReg64, locality_mem_status, locality_mem_setMem]
    all_goals first | exact old | exact write_preserves_read _ _ _ _ _ _ old
  case stp width r₁ r₂ address =>
    cases width <;> simp only [execute, Arm64.execInstWithSvc, Arm64.execStp]
    all_goals repeat' split
    all_goals simp only [mem_advance, locality_mem_writeReg64, locality_mem_status, locality_mem_setMem]
    all_goals first | exact old | exact write_preserves_read _ _ _ _ _ _ (write_preserves_read _ _ _ _ _ _ old)
  all_goals simp only [execute, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execLdp, Arm64.execAddSubImm,
    Arm64.execLogicalImm, Arm64.execMoveWide, Arm64.execBitfield, Arm64.execLogicalShift,
    Arm64.execAddSubShift, Arm64.execAddSubExt, Arm64.execDataProc1, Arm64.execAddSubCarry,
    Arm64.execDataProc3, Arm64.execCondSelect]
  all_goals repeat' split
  all_goals exact old

private theorem keeps_readable {Image : Type} {images : Image → Arm64.Program} {s t : State}
    {events : List InstructionObservation} (path : LinkedExecution images s events t)
    (p : BitVec 64) (n : Nat) (old : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction path with
  | nil => exact old
  | @step before out op image trace allowed live site fetched tail ih =>
    apply ih
    cases allowed with
    | localStep ok => exact local_can_read _ _ ok p n old
    | call => exact old
    | pure effect => rw [effect.keepsMemory]; exact old

private theorem keeps_writable {Image : Type} {images : Image → Arm64.Program} {s t : State}
    {events : List InstructionObservation} (path : LinkedExecution images s events t)
    (p : BitVec 64) (n : Nat) : t.mem.canWrite p n = s.mem.canWrite p n := by
  unfold Arm64.Memory.canWrite
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.allPerm, path.keeps_permissions p, ih (p + 1#64)]

end Access

theorem retains_readable {base : BitVec 64} {s t : State} {events}
    (run : LinkedExecution (imageAt base) s events t) (r : Region) (before : Readable s.mem r) :
    Readable t.mem r := by
  exact ⟨before.valid, fun p inside =>
    Access.keeps_readable run p 1 (before.read p inside)⟩

theorem retains_writable {base : BitVec 64} {s t : State} {events}
    (run : LinkedExecution (imageAt base) s events t) (r : Region) (before : Writable s.mem r) :
    Writable t.mem r := by
  exact ⟨before.valid, fun p inside =>
    (Access.keeps_writable run p 1).trans (before.write p inside)⟩

def seedFrame (s : State) : State := runDecoded initializeOne (openFrame s)

def powerEntry (s : State) : State := enteredPower (seedFrame s)

def entryEvents (s : State) : List InstructionObservation :=
  (decodedEvents (enter ++ savePointers) s ++ decodedEvents initializeOne (openFrame s)) ++
    powerEntryEvents (seedFrame s)

theorem Invocation.enter_power {base : BitVec 64} {s : State} (c : Invocation base s) :
    LinkedExecution (imageAt base) s (entryEvents s) (powerEntry s) ∧
      Opened (base := base) s (openFrame s) ∧ Seeded (openFrame s) (seedFrame s) ∧
      PowerEntry base (seedFrame s) (powerEntry s) := by
  have aligned := Crypto.Secp256k1.ModPow.ARM64.mask_aligned s.sp c.stackAlignment
  have saveAligned := Crypto.HMACSHA256.stackRegion_aligned s.sp 48 c.stackAlignment (by decide) (by have := c.stackAvailable; omega)
  obtain ⟨opening, a, opened, _, openingEvents⟩ := open_frame s c.start (c.loaded .wrapper) c.live (by simpa [Arm64.State.spAligned] using aligned)
    (Crypto.Secp256k1.ModPow.ARM64.mask_aligned _ saveAligned) c.save_writes
  have writable := retains_writable a (stackBuffer s) c.stackWrite
  have raw : WriteBlock (openFrame s).mem ((openFrame s).sp + 32#64) := by
    rw [opened.stack]
    have granted := writable_block (openFrame s).mem (stackBuffer s) 224 writable.valid writable.write (by change 224 + 32 ≤ 336; decide)
    have addr : s.sp - 144#64 + 32#64 = (stackBuffer s).base + BitVec.ofNat 64 224 := by
      unfold stackBuffer stackRegion
      bv_omega
    rwa [addr]
  have seedAlign : (openFrame s).sp &&& 15#64 = 0 := by
    rw [opened.stack]
    exact Crypto.Secp256k1.ModPow.ARM64.mask_aligned _
      (Crypto.HMACSHA256.stackRegion_aligned s.sp 144 c.stackAlignment (by decide) (by have := c.stackAvailable; omega))
  have seeded : Seeded (openFrame s) (seedFrame s) := initialize_one (openFrame s) seedAlign raw
  obtain ⟨seedTrace, seed⟩ := Crypto.Poly1305.ARM64.fragment_replay frame_checked.2.1 opened.pc
    (a.keeps_code (c.loaded .wrapper)) (seeded.live.trans opened.status)
  have b : LinkedExecution (imageAt base) (openFrame s) seedTrace (seedFrame s) :=
    Crypto.ARM64.Linked.replay_linked (imageAt := imageAt base) (routine := Image.wrapper) seed
      (Crypto.Poly1305.ARM64.checkStraightLine_permitted frame_checked.2.1)
  have next : (seedFrame s).pc = base + 44#64 := by rw [seeded.pc, opened.pc, BitVec.add_assoc]; rfl
  obtain ⟨path, entered⟩ := PointAffine.ARM64.enter_power (seedFrame s) next
    (seeded.live.trans opened.status) (b.keeps_code (a.keeps_code (c.loaded .wrapper)))
  have entryPath := (a.append b).append path
  rw [openingEvents, seed.decoded_events] at entryPath
  exact ⟨entryPath, opened, seeded, entered⟩

end Crypto.Secp256k1.PointAffine.ARM64
