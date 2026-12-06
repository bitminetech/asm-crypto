import Proofs.Ed25519PublicKey.ARM64PointMulReference
import Proofs.Ed25519PublicKey.NeutralPointWords

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.Ed25519.PublicKey (neutral prefixPoint PointWords ExtendedPoint)
open Crypto.Ed25519.PublicKey (neutralWordValue neutralWritten_coordinate neutralCoordinateWords neutralWords_reference)

def neutralCoordBase (s : Arm64.State) (i : Nat) := s.readReg64 .x15 + BitVec.ofNat 64 (32 * i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem neutralCoordinate_effect (s : Arm64.State) (i : Fin 4)
    (write : ∀ j : Fin 4, s.mem.canWrite (neutralCoordBase s i.val + BitVec.ofNat 64 (8 * j.val)) 8 = true) :
    let out := runDecoded (neutralCoordinate i.val) s
    out.mem = writeWords s.mem (neutralCoordBase s i.val) (fun j => neutralWordValue (4 * i.val + j)) 4 ∧
      out.readReg64 .x15 = s.readReg64 .x15 ∧ out.sp = s.sp ∧
      out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x19 = s.readReg64 .x19 := by
  have w0 := write 0
  have w1 := write 1
  have w2 := write 2
  have w3 := write 3
  have off : (BitVec.ofNat 12 (32 * i.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * i.val) :=
    (show ∀ j : Fin 4, (BitVec.ofNat 12 (32 * j.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * j.val) by decide +kernel) i
  have values : ∀ k : Fin 4,
      neutralWordValue (4 * k.val) = (if k.val = 1 ∨ k.val = 2 then 1#64 else 0#64) ∧
      neutralWordValue (4 * k.val + 1) = 0#64 ∧ neutralWordValue (4 * k.val + 2) = 0#64 ∧
      neutralWordValue (4 * k.val + 3) = 0#64 := by decide +kernel
  obtain ⟨v0, v1, v2, v3⟩ := values i
  simp (config := {decide := true}) [neutralCoordBase, Arm64.State.readReg64, Arm64.RegFile.read,
    BitVec.add_assoc] at w0 w1 w2 w3
  by_cases value : i.val = 1 ∨ i.val = 2 <;>
    simp (config := {decide := true}) [neutralCoordinate, neutralCoordBase, writeWords,
      runDecoded, Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm, Arm64.execMoveWide,
      Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.readReg, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.State.advancePC, Arm64.State.setMem, Arm64.Memory.writeSized,
      off, w0, w1, w2, w3, BitVec.add_assoc, value, v0, v1, v2, v3]

def neutralPrefix (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => runDecoded (neutralCoordinate n) (neutralPrefix s n)

theorem neutralPrefix_run (s : Arm64.State) (n : Nat) :
    neutralPrefix s n = runDecoded ((List.range n).flatMap neutralCoordinate) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [neutralPrefix, ih, List.range_succ, List.flatMap_append, run_append]
    simp

private theorem neutralFourWrites (m : Arm64.Memory) (p : BitVec 64) (n : Nat) :
    writeWords (writeWords m p neutralWordValue (4 * n)) (p + BitVec.ofNat 64 (32 * n))
      (fun j => neutralWordValue (4 * n + j)) 4 = writeWords m p neutralWordValue (4 * (n + 1)) := by
  rw [Nat.mul_succ]
  have offsets (k : Nat) : 8 * (4 * n + k) = 32 * n + 8 * k := by omega
  have zeroOffset : 8 * (4 * n) = 32 * n := by omega
  simp only [writeWords, offsets, BitVec.ofNat_add, BitVec.add_assoc, Nat.add_zero, Nat.mul_zero,
    zeroOffset, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

set_option maxRecDepth 8192 in
theorem neutralPrefix_effect (s : Arm64.State)
    (grants : ∀ j : Fin 16, s.mem.canWrite (s.readReg64 .x15 + BitVec.ofNat 64 (8 * j.val)) 8 = true)
    (n : Nat) (bound : n ≤ 4) :
    let out := neutralPrefix s n
    out.mem = writeWords s.mem (s.readReg64 .x15) neutralWordValue (4 * n) ∧
      out.readReg64 .x15 = s.readReg64 .x15 ∧ out.sp = s.sp ∧
      out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x19 = s.readReg64 .x19 := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let mid := neutralPrefix s n
    let i : Fin 4 := ⟨n, by omega⟩
    obtain ⟨mem, ptr, stack, scalar, target⟩ := ih (by omega)
    have write (j : Fin 4) : mid.mem.canWrite (neutralCoordBase mid i.val + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
      rw [show mid.mem = _ from mem, Crypto.HMACSHA256.ARM64.writeWords_canWrite,
        neutralCoordBase, show mid.readReg64 .x15 = _ from ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
      have offsets : 32 * i.val + 8 * j.val = 8 * (4 * i.val + j.val) := by omega
      rw [offsets]
      exact grants ⟨4 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
    obtain ⟨written, localPtr, localSP, localScalar, localTarget⟩ := neutralCoordinate_effect mid i write
    refine ⟨?_, localPtr.trans ptr, localSP.trans stack, localScalar.trans scalar, localTarget.trans target⟩
    rw [show (neutralPrefix s (n + 1)).mem = _ from written, show mid.mem = _ from mem,
      neutralCoordBase, show mid.readReg64 .x15 = _ from ptr]
    exact neutralFourWrites s.mem _ n

theorem mulIndex_effect (s : Arm64.State) :
    let out := runDecoded mulIndexCode s
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.readReg64 .x21 = 255#64 ∧
      out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x19 = s.readReg64 .x19 := by
  simp (config := {decide := true}) [mulIndexCode, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

theorem neutralCode_initializes (s : Arm64.State)
    (ptr : s.readReg64 .x15 = s.sp)
    (grants : ∀ j : Fin 16, s.mem.canWrite (s.readReg64 .x15 + BitVec.ofNat 64 (8 * j.val)) 8 = true) :
    accumulator (runDecoded mulIndexCode (runDecoded neutralCode s)) = neutral := by
  let out := runDecoded neutralCode s
  have shape : neutralPrefix s 4 = out := neutralPrefix_run s 4
  have state := neutralPrefix_effect s grants 4 (by decide)
  have started := mulIndex_effect out
  have memory : out.mem = writeWords s.mem s.sp neutralWordValue 16 := by
    rw [← ptr, ← shape]
    exact state.1
  have stack : out.sp = s.sp := by rw [← shape]; exact state.2.2.1
  unfold accumulator pointAt fieldAt
  change ((⟨_, _, _, _⟩ : PointWords).point = neutral)
  rw [started.1, started.2.1, stack, memory]
  have zero := neutralWritten_coordinate s.mem s.sp 0
  change readWords _ (s.sp + 0#64) = _ at zero
  rw [BitVec.add_zero] at zero
  have one : readWords (writeWords s.mem s.sp neutralWordValue 16) (s.sp + 32) = neutralCoordinateWords 1 :=
    neutralWritten_coordinate s.mem s.sp 1
  have two : readWords (writeWords s.mem s.sp neutralWordValue 16) (s.sp + 64) = neutralCoordinateWords 2 :=
    neutralWritten_coordinate s.mem s.sp 2
  have three : readWords (writeWords s.mem s.sp neutralWordValue 16) (s.sp + 96) = neutralCoordinateWords 3 :=
    neutralWritten_coordinate s.mem s.sp 3
  rw [zero, one, two, three]
  exact neutralWords_reference

theorem mulEntered_initial (s : Arm64.State) (q : ExtendedPoint) (scalar : Nat)
    (ptr : (mulBaseSaved s).readReg64 .x15 = (mulBaseSaved s).sp)
    (grants : ∀ j : Fin 16, (mulBaseSaved s).mem.canWrite
      ((mulBaseSaved s).readReg64 .x15 + BitVec.ofNat 64 (8 * j.val)) 8 = true) :
    accumulator (mulEntered s) = prefixPoint q scalar 256 0 :=
  neutralCode_initializes (mulBaseSaved s) ptr grants

end Crypto.Ed25519.PublicKey.ARM64
