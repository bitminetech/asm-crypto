import Proofs.Ed25519PointMul.ARM64EntryReplay
import Proofs.Ed25519PublicKey.ARM64SnapshotCoordinateTrace

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.Ed25519.PublicKey.ARM64
  (snapshotCoordinate snapshotSrc snapshotDst CoordinateSnapshotGrant snapshotCoordinate_effect copiedCoordinate snapshotEvents snapshotCoordinate_observations)

def copyDst (s : State) : Word := s.sp - 480#64 + 256#64
def copyWords (s : State) (i : Nat) : Word := s.mem.read64 ((inputPoint s).base + BitVec.ofNat 64 (8 * i))
def copyMemory (s : State) (n : Nat) : Arm64.Memory := writeWords (frameMem s 96#64) (copyDst s) (copyWords s) (4 * n)

theorem copyAddress (s : State) (i : Nat) :
    copyDst s + BitVec.ofNat 64 i = (stackRegion s).base + BitVec.ofNat 64 (992 + i) := by
  unfold copyDst stackRegion
  simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
  bv_omega

theorem copyFrame {base : Word} (c : Invocation base) (n : Nat) (count : n ≤ 4) (p : Word)
    (outside : ¬(stackRegion c.cpu).Contains p) : (copyMemory c.cpu n).cells p = c.cpu.mem.cells p := by
  have copyOff : 4 * n * 8 ≤ (p - copyDst c.cpu).toNat := by
    by_contra! close
    rw [← address_reconstruct (copyDst c.cpu) p] at outside
    rw [copyAddress] at outside
    exact outside (caller_region_contains_offset _ (stackFits c) _ (by change 992 + _ < 1216; omega))
  have saveOff : 96 ≤ (p - (c.cpu.sp - 96#64)).toNat := by
    by_contra! close
    rw [← address_reconstruct (c.cpu.sp - 96#64) p] at outside
    have slot : c.cpu.sp - 96#64 + BitVec.ofNat 64 (p - (c.cpu.sp - 96#64)).toNat =
        (stackRegion c.cpu).base + BitVec.ofNat 64 (1120 + (p - (c.cpu.sp - 96#64)).toNat) := by
      unfold stackRegion
      simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
      bv_omega
    rw [slot] at outside
    exact outside (caller_region_contains_offset _ (stackFits c) _ (by change 1120 + _ < 1216; omega))
  unfold copyMemory frameMem
  rw [writeWords_outside _ _ _ _ _ (by omega), writeWords_outside _ _ _ _ _ saveOff]

structure CopyPrefix (s t : State) (n : Nat) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 (44 + 24 * n)
  live : t.status = s.status
  stack : t.sp = s.sp - 480#64
  target : t.readReg64 .x15 = t.sp
  source : t.readReg64 .x1 = s.readReg64 .x1
  result : t.readReg64 .x19 = s.readReg64 .x2
  scalar : t.readReg64 .x20 = s.readReg64 .x0
  mem : t.mem = copyMemory s n

private theorem copy_decode : ∀ i : Fin 4,
    checkStraightLine pointMulProgram (44 + 24 * i.val) (snapshotCoordinate .x1 (32 * i.val) (256 + 32 * i.val)) = true :=
  by decide +kernel

private theorem offset12 (n : Nat) (fits : n < 4096) :
    (BitVec.ofNat 12 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 12 ≤ 64),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by exact fits), Nat.mod_eq_of_lt (by omega)]

private theorem snapshotSource {s t : State} {n : Nat} (c : CopyPrefix s t n) (bound : n < 4) :
    snapshotSrc t .x1 (32 * n) = (inputPoint s).base + BitVec.ofNat 64 (32 * n) := by
  unfold snapshotSrc inputPoint
  rw [c.source]
  have small : 32 * n < 4096 := by omega
  rw [offset12 _ small]

private theorem snapshotDest {s t : State} {n : Nat} (c : CopyPrefix s t n) (bound : n < 4) :
    snapshotDst t (256 + 32 * n) = copyDst s + BitVec.ofNat 64 (32 * n) := by
  unfold snapshotDst copyDst
  rw [c.target, c.stack]
  have small : 256 + 32 * n < 4096 := by omega
  rw [offset12 _ small, BitVec.ofNat_add]
  exact (BitVec.add_assoc _ _ _).symm

private theorem copyGrants {base : Word} {t : State} {n : Nat} {events}
    (c : Invocation base) (run : LinkedExecution (image base) c.cpu events t)
    (prior : CopyPrefix c.cpu t n) (bound : n < 4) :
    CoordinateSnapshotGrant t .x1 (32 * n) (256 + 32 * n) := by
  constructor
  · intro i
    rw [snapshotSource prior bound, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keepsReadable run _ _ (caller_region_read _ _ c.inputFits c.inputRead _ 8
      (by change 32 * n + 8 * i.val + 8 ≤ 128; have := i.isLt; omega))
  · intro i
    rw [snapshotDest prior bound, BitVec.add_assoc, ← BitVec.ofNat_add, copyAddress]
    exact keepsWritable run _ _ (caller_region_write _ _ (stackFits c) c.stackWrite _ 8
      (by change 992 + (32 * n + 8 * i.val) + 8 ≤ 1216; have := i.isLt; omega))

private theorem copyReads {base : Word} {t : State} {n : Nat} (c : Invocation base)
    (prior : CopyPrefix c.cpu t n) (bound : n < 4) (j : Nat) (small : j < 4) :
    t.mem.read64 (snapshotSrc t .x1 (32 * n) + BitVec.ofNat 64 (8 * j)) = copyWords c.cpu (4 * n+j) := by
  rw [snapshotSource prior bound]
  unfold copyWords
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * n + 8 * j = 8*(4 * n+j) by omega]
  apply read64_eq_of_cells
  intro k
  rw [prior.mem, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply copyFrame c n (by omega)
  intro stack
  have input := caller_region_contains_offset _ c.inputFits (8*(4 * n+j) + k.val)
    (by change 8*(4 * n+j) + k.val < 128; have := k.isLt; omega)
  exact c.inputSeparate _ ⟨stack, input⟩

private theorem copyChunk {base : Word} {t : State} {n : Nat} (c : Invocation base)
    (prior : CopyPrefix c.cpu t n) (bound : n < 4) :
    copiedCoordinate t (snapshotSrc t .x1 (32 * n)) (snapshotDst t (256+32 * n)) =
      copyMemory c.cpu (n+1) := by
  have r0 := copyReads c prior bound 0 (by decide)
  have r1 := copyReads c prior bound 1 (by decide)
  have r2 := copyReads c prior bound 2 (by decide)
  have r3 := copyReads c prior bound 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at r0
  change _ = copyWords c.cpu (4 * n+1) at r1
  change _ = copyWords c.cpu (4 * n+2) at r2
  change _ = copyWords c.cpu (4 * n+3) at r3
  unfold copiedCoordinate
  rw [r0, r1, r2, r3, snapshotDest prior bound, prior.mem]
  unfold copyMemory
  have mult : 4 * (n + 1) = (4 * n)+1+1+1+1 := by omega
  rw [mult]
  simp only [writeWords, BitVec.add_assoc, ← BitVec.ofNat_add]
  have a0 : 32 * n = 8*(4 * n) := by omega
  have a1 : 32 * n+8 = 8*(4 * n+1) := by omega
  have a2 : 32 * n+16 = 8*(4 * n+1+1) := by omega
  have a3 : 32 * n+24 = 8*(4 * n+1+1+1) := by omega
  rw [a1, a2, a3, a0]

def copyTrace (pc sp point : Word) : Nat → List InstructionObservation
  | 0 => entryHeadTrace pc sp
  | n + 1 => copyTrace pc sp point n ++
    snapshotEvents (pc + BitVec.ofNat 64 (44 + 24 * n)) (sp - 480#64)
      (point + BitVec.ofNat 64 (32 * n)) (sp - 480#64 + 256#64 + BitVec.ofNat 64 (32 * n))

set_option maxHeartbeats 1700000 in
theorem copyReplay {base : Word} (c : Invocation base) (n : Nat) (bound : n ≤ 4) :
    ∃ t events, LinkedExecution (image base) c.cpu events t ∧ events.length = 11 + 6 * n ∧ CopyPrefix c.cpu t n ∧ events = copyTrace c.cpu.pc c.cpu.sp (inputPoint c.cpu).base n := by
  induction n with
  | zero =>
    obtain ⟨events, path, count, trace⟩ := entryReplay c
    have h := entryHead c
    exact ⟨_, events, path, by omega, ⟨h.pc, h.live, h.stack, h.copy, h.input, h.result, h.scalar, h.memory⟩, trace⟩
  | succ n ih =>
    obtain ⟨t, priorEvents, priorPath, priorCount, prior, priorTrace⟩ := ih (by omega)
    let coordinate := snapshotCoordinate .x1 (32 * n) (256+32 * n)
    have effect := snapshotCoordinate_effect t .x1 (32 * n) (256+32 * n) (.inl rfl)
      (copyGrants c priorPath prior (by omega))
    have pc : t.pc = base + BitVec.ofNat 64 (44 + 24 * n) := prior.pc.trans (by rw [c.entry])
    obtain ⟨lastEvents, step, stepCount, stepTrace⟩ := localFragment_exact (copy_decode ⟨n, by omega⟩) pc
      (priorPath.keeps_code c.wrapper) (effect.status.trans (prior.live.trans c.running))
    refine ⟨runDecoded coordinate t, _, priorPath.append step, ?_, ⟨?_, effect.status.trans prior.live,
      effect.stack.trans prior.stack, effect.localBase.trans (prior.target.trans effect.stack.symm),
      effect.left.trans prior.source, effect.target.trans prior.result, effect.scalar.trans prior.scalar,
      effect.memory.trans (copyChunk c prior (by omega))⟩, ?_⟩
    · rw [List.length_append, priorCount, stepCount]
      change 11 + 6 * n + 6 = 11 + 6*(n+1)
      omega
    · rw [effect.pc, prior.pc, BitVec.add_assoc]
      congr 1
      rw [← show BitVec.ofNat 64 24 = 24#64 from rfl, ← BitVec.ofNat_add]
      congr 1

    · rw [copyTrace, priorTrace, stepTrace, observe_eq_decoded,
        snapshotCoordinate_observations _ _ _ _ (.inl rfl) (copyGrants c priorPath prior (by omega)),
        prior.pc, prior.stack, snapshotSource prior (by omega), snapshotDest prior (by omega), copyDst]

theorem copyValue {s t : State} (stack : t.sp = s.sp - 480#64) (memory : t.mem = copyMemory s 4) :
    pointAt t (t.sp + 256#64) = pointAt s (inputPoint s).base := by
  apply Vector.ext
  intro j hj
  let word := j / 8
  let byte : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have address (p : Word) : p + BitVec.ofNat 64 (8 * word) + BitVec.ofNat 64 byte.val =
      p + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 1
    dsimp [word, byte]
    exact congrArg (BitVec.ofNat 64) (Nat.div_add_mod j 8)
  have stored := writeWords_byte (frameMem s 96#64) (copyDst s) (copyWords s) 16 word byte
    (by dsimp [word]; omega) (by decide)
  rw [address, copyWords, read64_byte, address] at stored
  simp only [pointAt, Vector.getElem_ofFn, stack, memory]
  exact congrArg UInt8.ofBitVec stored

end Crypto.Ed25519.PointMul.ARM64
