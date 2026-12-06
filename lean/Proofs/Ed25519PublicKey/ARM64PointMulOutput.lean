import Proofs.Ed25519PublicKey.ARM64PointMulReference
import Proofs.Ed25519PublicKey.ARM64PowerResult

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.ARM64.Imported (address_delta)
open Crypto.X25519.Add.ARM64 (storeWords readWords nthWord)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Poly1305.ARM64 (leave_caller run_append)

def mulCopySetup : Arm64.Instr := .addSubImm .W64 .ADD .x15 .sp 0#12 false
def mulCopyReady (s : Arm64.State) := runDecoded [mulCopySetup] s
def mulDest (s : Arm64.State) (i : Nat) := s.readReg64 .x19 + BitVec.ofNat 64 (32 * i)
def mulSource (s : Arm64.State) (i : Nat) := s.readReg64 .x15 + BitVec.ofNat 64 (32 * i)

structure MulCopyCoordinateAccess (s : Arm64.State) (i : Fin 4) : Prop where
  read : ∀ j : Fin 4, s.mem.canRead (mulSource s i.val + BitVec.ofNat 64 (8 * j.val)) 8 = true
  write : ∀ j : Fin 4, s.mem.canWrite (mulDest s i.val + BitVec.ofNat 64 (8 * j.val)) 8 = true

structure MulCopyCoordinateView (s out : Arm64.State) (i : Nat) : Prop where
  memory : out.mem = storeWords s.mem (mulDest s i) (readWords s.mem (mulSource s i))
  source : out.readReg64 .x15 = s.readReg64 .x15
  dest : out.readReg64 .x19 = s.readReg64 .x19
  stack : out.sp = s.sp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulOutputCoordinate_effect (s : Arm64.State) (i : Fin 4) (ready : MulCopyCoordinateAccess s i) :
    MulCopyCoordinateView s (runDecoded (mulOutputCoordinate i.val) s) i.val := by
  have r0 := ready.read 0
  have r1 := ready.read 1
  have r2 := ready.read 2
  have r3 := ready.read 3
  have w0 := ready.write 0
  have w1 := ready.write 1
  have w2 := ready.write 2
  have w3 := ready.write 3
  have off : (BitVec.ofNat 12 (32 * i.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * i.val) := by
    exact (show ∀ j : Fin 4, (BitVec.ofNat 12 (32 * j.val)).zeroExtend 64 =
      BitVec.ofNat 64 (32 * j.val) by decide +kernel) i
  simp (config := {decide := true}) [mulSource, mulDest, Arm64.State.readReg64, Arm64.RegFile.read,
    BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3
  constructor <;>
    simp (config := {decide := true}) [mulOutputCoordinate, mulSource, mulDest, readWords, storeWords,
      runDecoded, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.execAddSubImm,
      Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.readReg, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.State.advancePC, Arm64.State.setMem, Arm64.Memory.readSized, Arm64.Memory.writeSized,
      off, r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc]

def mulCopyPrefix (s : Arm64.State) : Nat → Arm64.State
  | 0 => mulCopyReady s
  | n + 1 => runDecoded (mulOutputCoordinate n) (mulCopyPrefix s n)

structure MulOutputCopyAccess (s : Arm64.State) : Prop where
  coordinate : ∀ i : Fin 4, MulCopyCoordinateAccess (mulCopyPrefix s i.val) i
  outside : ∀ coordinate : Fin 4, ∀ j : Fin 128,
    32 ≤ (s.sp + BitVec.ofNat 64 j.val - mulDest s coordinate.val).toNat

theorem preserveCopySetup (s : Arm64.State) :
    (mulCopyReady s).readReg64 .x15 = s.sp ∧ (mulCopyReady s).readReg64 .x19 = s.readReg64 .x19 ∧
      (mulCopyReady s).mem = s.mem := by
  simp (config := {decide := true}) [mulCopyReady, mulCopySetup, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

structure MulCopyPrefixView (s out : Arm64.State) (n : Nat) : Prop where
  source : out.readReg64 .x15 = s.sp
  dest : out.readReg64 .x19 = s.readReg64 .x19
  memory : ∀ i : Fin 128, out.mem.cells (s.sp + BitVec.ofNat 64 i.val) = s.mem.cells (s.sp + BitVec.ofNat 64 i.val)
  copied : ∀ i < n, readWords out.mem (mulDest s i) = readWords s.mem (s.sp + BitVec.ofNat 64 (32 * i))

private theorem storeOutside (m : Arm64.Memory) (target : Word) (value : Crypto.X25519.Add.Words)
    (p : Word) (outside : 32 ≤ (p - target).toNat) :
    (storeWords m target value).cells p = m.cells p := by
  rw [show storeWords m target value = writeWords m target (nthWord value) 4 by
    simp [storeWords, writeWords, nthWord]]
  exact writeWords_outside _ _ _ 4 _ outside

theorem readWords_agree (m n : Arm64.Memory) (p : Word)
    (same : ∀ j : Fin 32, m.cells (p + BitVec.ofNat 64 j.val) = n.cells (p + BitVec.ofNat 64 j.val)) :
    readWords m p = readWords n p := by
  have word (off : Nat) (bound : off ≤ 24) :
      m.read64 (p + BitVec.ofNat 64 off) = n.read64 (p + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same ⟨off + j.val, by omega⟩
  have low : m.read64 p = n.read64 p := by simpa using word 0 (by decide)
  have a : m.read64 (p + 8) = n.read64 (p + 8) := word 8 (by decide)
  have b : m.read64 (p + 16) = n.read64 (p + 16) := word 16 (by decide)
  have c : m.read64 (p + 24) = n.read64 (p + 24) := word 24 (by decide)
  unfold readWords
  rw [low, a, b, c]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulCopyPrefix_result (s : Arm64.State) (access : MulOutputCopyAccess s) (n : Nat) (bound : n ≤ 4) :
    MulCopyPrefixView s (mulCopyPrefix s n) n := by
  induction n with
  | zero =>
    obtain ⟨r, w, mem⟩ := preserveCopySetup s
    exact ⟨r, w, fun _ => by rw [show (mulCopyPrefix s 0).mem = _ from mem],
      fun _ impossible => (Nat.not_lt_zero _ impossible).elim⟩
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    let mid := mulCopyPrefix s n
    let out := mulCopyPrefix s (n + 1)
    have before := ih (by omega)
    have step := mulOutputCoordinate_effect mid i (access.coordinate i)
    have write : out.mem = storeWords mid.mem (mulDest s n) (readWords mid.mem (s.sp + BitVec.ofNat 64 (32 * n))) := by
      rw [show out.mem = _ from step.memory, mulDest, before.dest, mulSource, before.source]
      rfl
    refine ⟨step.source.trans before.source, step.dest.trans before.dest, ?_, ?_⟩
    · intro j
      rw [write, storeOutside _ _ _ _ (access.outside i j)]
      exact before.memory j
    · intro j valid
      rw [write]
      by_cases last : j = n
      · subst j
        rw [readStoredWords]
        apply readWords_agree
        intro k
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact before.memory ⟨32 * n + k.val, by have := k.isLt; omega⟩
      · have past : j < n := by omega
        have same : readWords out.mem (mulDest s j) = readWords mid.mem (mulDest s j) := by
          apply readWords_agree
          intro k
          rw [write]
          apply storeOutside
          unfold mulDest
          have delta (base : Word) (a b c : Nat) :
              base + BitVec.ofNat 64 a + BitVec.ofNat 64 b - (base + BitVec.ofNat 64 c) =
                BitVec.ofNat 64 (a + b) - BitVec.ofNat 64 c := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.add_comm base, BitVec.add_sub_cancel]
          rw [delta]
          have checked : ∀ a b : Fin 4, a.val < b.val → ∀ c : Fin 32,
              32 ≤ (BitVec.ofNat 64 (32 * a.val + c.val) - BitVec.ofNat 64 (32 * b.val)).toNat := by decide +kernel
          exact checked ⟨j, by omega⟩ i past k
        rw [← write, same]
        exact before.copied j past

theorem mulOutput_shape (s : Arm64.State) :
    runDecoded mulOutputCode s = mulCopyPrefix s 4 := by
  have code : mulOutputCode = [mulCopySetup] ++ mulOutputCoordinate 0 ++ mulOutputCoordinate 1 ++
      mulOutputCoordinate 2 ++ mulOutputCoordinate 3 := rfl
  rw [code]
  simp only [run_append, mulCopyPrefix, mulCopyReady]

set_option maxRecDepth 8192 in
theorem mulCopy_outside (s : Arm64.State) (access : MulOutputCopyAccess s) (p : Word)
    (apart : ∀ i : Fin 4, 32 ≤ (p - mulDest s i.val).toNat) (n : Nat) (fits : n ≤ 4) :
    (mulCopyPrefix s n).mem.cells p = s.mem.cells p := by
  induction n with
  | zero => rw [mulCopyPrefix, (preserveCopySetup s).2.2]
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    have step := mulOutputCoordinate_effect (mulCopyPrefix s n) i (access.coordinate i)
    have prev := mulCopyPrefix_result s access n (by omega)
    have dest : mulDest (mulCopyPrefix s n) i.val = mulDest s i.val := by
      unfold mulDest
      rw [prev.dest]
    rw [mulCopyPrefix, step.memory, dest,
      storeOutside _ _ _ _ (apart i)]
    exact ih (by omega)

private theorem mulOutput_point (s : Arm64.State) (access : MulOutputCopyAccess s) :
    pointAt (runDecoded mulOutputCode s) (s.readReg64 .x19) = pointAt s s.sp := by
  have copied := (mulCopyPrefix_result s access 4 (by decide)).copied
  rw [mulOutput_shape]
  have a : readWords (mulCopyPrefix s 4).mem (s.readReg64 .x19) = readWords s.mem s.sp := by
    simpa [mulDest] using copied 0 (by decide)
  have b : readWords (mulCopyPrefix s 4).mem (s.readReg64 .x19 + 32) = readWords s.mem (s.sp + 32) :=
    copied 1 (by decide)
  have c : readWords (mulCopyPrefix s 4).mem (s.readReg64 .x19 + 64) = readWords s.mem (s.sp + 64) :=
    copied 2 (by decide)
  have d : readWords (mulCopyPrefix s 4).mem (s.readReg64 .x19 + 96) = readWords s.mem (s.sp + 96) :=
    copied 3 (by decide)
  unfold pointAt fieldAt
  rw [a, b, c, d]

private theorem mulRestore_mem (s : Arm64.State)
    (aligned : ((s.sp + 384#64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 384#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded mulRestore s).mem = s.mem := by
  unfold mulRestore
  rw [leave_caller s 384#12 aligned readable]
  rfl

open Crypto.Ed25519.PublicKey (ExtendedPoint scalarMul prefixPoint_complete)

structure MulReturnMath (s : Arm64.State) : Prop where
  output : MulOutputCopyAccess (mulFinished s)
  destination : (mulFinished s).readReg64 .x19 = s.readReg64 .x0
  aligned : (((mulOutput s).sp + 384#64) &&& 15#64 == 0#64) = true
  readable : ∀ i : Fin 12, (mulOutput s).mem.canRead
    ((mulOutput s).sp + 384#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

attribute [local irreducible] mulPrefix runDecoded mulFinished

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulReturned_reference {base s q scalar}
    (path : PointMulPlacement base s) (input : MulReferencePlacement base s q scalar)
    (final : MulReturnMath s) :
    (pointAt (mulReturned s) (s.readReg64 .x0)).point = scalarMul q 256 scalar := by
  have copied := mulOutput_point (mulFinished s) final.output
  rw [final.destination] at copied
  have copyResult : pointAt (mulOutput s) (s.readReg64 .x0) = pointAt (mulFinished s) (mulFinished s).sp := copied
  have unchanged : (mulReturned s).mem = (mulOutput s).mem :=
    mulRestore_mem (mulOutput s) final.aligned final.readable
  have moved : pointAt (mulReturned s) (s.readReg64 .x0) = pointAt (mulOutput s) (s.readReg64 .x0) := by
    unfold pointAt fieldAt
    rw [unchanged]
  rw [moved, copyResult]
  change accumulator (mulFinished s) = _
  unfold mulFinished
  exact (mulPrefix_reference path input 256 (by decide)).trans (prefixPoint_complete q scalar 256)

end Crypto.Ed25519.PublicKey.ARM64
