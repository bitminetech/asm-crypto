import Proofs.HMACSHA256.EncodedByteList
import Proofs.Poly1305.RISCV64CallerFrame
import Proofs.Ed25519PublicKey.RISCV64PointSnapshot
import Proofs.SHA512Block.RISCV64SeedDescriptor

namespace Crypto.Ed25519.Expand.RISCV64

open Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells read64_byte)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.SHA512Block.RISCV64 (seedWrapperDescriptor seedWrapperSource)

def expandHeader : List Op :=
  [scalar (.add 8 0 11) 2,
    scalar (.addi 5 0 56#64) 4, scalar (.store .double 5 2 0#64) 2,
    scalar (.addi 5 0 24#64) 2, scalar (.store .double 5 2 8#64) 2,
    scalar (.addi 5 0 32#64) 4, scalar (.store .double 5 2 16#64) 2]

def expandCopy := snapshotCode 10#5 24 4

def expandCall : List Op :=
  [scalar (.add 10 0 2) 2, scalar (.add 11 0 8) 2, .core (.core (.jal 1#5 (-3994#64)))]

def expandImage : List (Array UInt8) :=
  let old := Ed25519PublicKeyImage.RISCV64.expand
  let moved := old.set 14 #[0x2e, 0x84]
  let first := moved.set 21 #[0x83, 0x32, 0x05, 0x00]
  let second := first.set 23 #[0x83, 0x32, 0x85, 0x00]
  let third := second.set 25 #[0x83, 0x32, 0x05, 0x01]
  third.set 27 #[0x83, 0x32, 0x85, 0x01]

def expandSaveImage := expandImage.take 14
def expandSave (s : CPU) := execute (callerEnter 64) s

def expandHeaderImage := (expandImage.drop 14).take 7
def expandCopyImage := (expandImage.drop 21).take 8
def expandCallImage := (expandImage.drop 29).take 3

theorem expandSetup_decodes :
    expandHeaderImage.mapM decodeChunk = some expandHeader ∧
    expandCopyImage.mapM decodeChunk = some expandCopy ∧
    expandCallImage.mapM decodeChunk = some expandCall := by decide +kernel

def expandHeaderRun (s : CPU) := execute expandHeader s
def expandCopied (s : CPU) := execute expandCopy (expandHeaderRun s)
def expandHashEntry (s : CPU) := execute expandCall (expandCopied s)

private def headerWord (i : Nat) : Addr := if i = 0 then 56#64 else if i = 1 then 24#64 else 32#64

structure ExpandHeaderView (s out : CPU) : Prop where
  memory : out.mem = writeWords s.mem (s.reg 2#5) headerWord 3
  stack : out.reg 2#5 = s.reg 2#5
  dest : out.reg 8#5 = s.reg 11#5
  seed : out.reg 10#5 = s.reg 10#5
  pc : out.pc = s.pc + 18#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem expandHeader_effect (s : CPU) : ExpandHeaderView s (expandHeaderRun s) := by
  constructor <;>
    simp (config := {decide := true}) [expandHeaderRun, expandHeader, headerWord, writeWords, execute,
      scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.Width.store, CPU.advance, CPU.put, CPU.reg, CPU.write,
      BitVec.add_assoc]

structure ExpandCallView (s out : CPU) : Prop where
  memory : out.mem = s.mem
  ctx : out.reg 10#5 = s.reg 2#5
  dest : out.reg 11#5 = s.reg 8#5
  stack : out.reg 2#5 = s.reg 2#5
  savedDst : out.reg 8#5 = s.reg 8#5
  link : out.reg 1#5 = s.pc + 8#64
  target : out.pc = s.pc - 3990#64

theorem expandCall_effect (s : CPU) : ExpandCallView s (execute expandCall s) := by
  constructor <;>
    simp (config := {decide := true}) [expandCall, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc, BitVec.sub_eq_add_neg]

structure ExpandSeedPlacement (s : CPU) (seed : Vector UInt8 32) : Prop where
  bytes : ∀ i : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec
  descriptorSeparate : ∀ i : Fin 32, 24 ≤ (s.reg 10#5 + BitVec.ofNat 64 i.val - s.reg 2#5).toNat
  copySeparate : ∀ i : Fin 4, ∀ j : Fin 8, 32 ≤
    (s.reg 10#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (s.reg 2#5 + 24#64)).toNat

private theorem seedSnapshot (s : CPU) (seed : Vector UInt8 32) (inv : ExpandSeedPlacement s seed) :
    PointSnapshot (expandHeaderRun s) (expandCopied s) 10#5 24 4 := by
  have head := expandHeader_effect s
  apply snapshot_effect_bounded _ _ (by decide)
  intro i j
  rw [head.seed, snapshotBase, head.stack]
  exact inv.copySeparate i j

private theorem headerRead (s : CPU) (i : Fin 3) :
    (expandHeaderRun s).mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) = headerWord i.val := by
  rw [(expandHeader_effect s).memory]
  exact writeWords_word _ _ _ 3 i.val i.isLt (by decide)

private theorem header_kept (s : CPU) (seed : Vector UInt8 32) (inv : ExpandSeedPlacement s seed)
    (i : Fin 3) :
    (expandCopied s).mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) = headerWord i.val := by
  have packed := seedSnapshot s seed inv
  have head := expandHeader_effect s
  rw [← headerRead s i]
  apply read64_eq_of_cells
  intro j
  rw [packed.memory, snapshotBase, head.stack]
  apply writeWords_outside
  have small : ∀ (a : Fin 3) (b : Fin 8), 32 ≤
    (BitVec.ofNat 64 (8 * a.val) + BitVec.ofNat 64 b.val - 24#64).toNat := by decide +kernel
  rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm (s.reg 2#5), BitVec.add_sub_cancel]
  exact small i j

structure ExpandHashEntryView (s out : CPU) (seed : Vector UInt8 32) : Prop where
  descriptor : seedWrapperDescriptor out = s.reg 2#5
  dest : out.reg 11#5 = s.reg 11#5
  stack : out.reg 2#5 = s.reg 2#5
  savedDst : out.reg 8#5 = s.reg 11#5
  len : out.mem.read64 (seedWrapperDescriptor out + 16#64) = 32#64
  source : seedWrapperSource out = s.reg 2#5 + 24#64
  seedBytes : ∀ i : Fin 32, out.mem.read8 (seedWrapperSource out + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec
  link : out.reg 1#5 = s.pc + 50#64
  target : out.pc = s.pc - 3948#64

private theorem seedSnapshot_words (s : CPU) (seed : Vector UInt8 32) (inv : ExpandSeedPlacement s seed)
    (i : Fin 4) :
    (expandCopied s).mem.read64 (s.reg 2#5 + 24#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.read64 (s.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) := by
  have packed := seedSnapshot s seed inv
  have head := expandHeader_effect s
  rw [packed.memory]
  have addr : snapshotBase (expandHeaderRun s) 24 = s.reg 2#5 + 24#64 := by rw [snapshotBase, head.stack]
  rw [← addr, writeWords_word _ _ _ 4 i.val i.isLt (by decide), snapshotWord, head.seed, head.memory]
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inv.descriptorSeparate ⟨_, by have := i.isLt; have := j.isLt; omega⟩

private theorem seedSnapshot_bytes (s : CPU) (seed : Vector UInt8 32) (inv : ExpandSeedPlacement s seed)
    (i : Fin 32) : (expandCopied s).mem.read8 (s.reg 2#5 + 24#64 + BitVec.ofNat 64 i.val) =
      seed[i.val].toBitVec := by
  let word : Fin 4 := ⟨i.val / 8, by have := i.isLt; omega⟩
  let byte : Fin 8 := ⟨i.val % 8, by omega⟩
  have lo : 8 * word.val + byte.val = i.val := by dsimp [word, byte]; omega
  have source := read64_byte s.mem (s.reg 10#5 + BitVec.ofNat 64 (8 * word.val)) byte
  have target := read64_byte (expandCopied s).mem (s.reg 2#5 + 24#64 + BitVec.ofNat 64 (8 * word.val)) byte
  rw [seedSnapshot_words s seed inv word] at target
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, lo] at source target
  exact target.symm.trans (source.trans (inv.bytes i))

private theorem expandTargetOffset (p : BitVec 64) : p + 42#64 - 3990#64 = p - 3948#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

attribute [local irreducible] expandHeaderRun expandCopied

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem expandHashEntry_effect (s : CPU) (seed : Vector UInt8 32) (inv : ExpandSeedPlacement s seed) :
    ExpandHashEntryView s (expandHashEntry s) seed := by
  have head := expandHeader_effect s
  have copy := seedSnapshot s seed inv
  have call : ExpandCallView (expandCopied s) (expandHashEntry s) := expandCall_effect (expandCopied s)
  have base : (expandCopied s).reg 2#5 = s.reg 2#5 := (copy.preserved _ (by decide)).trans head.stack
  have dst : (expandCopied s).reg 8#5 = s.reg 11#5 := (copy.preserved _ (by decide)).trans head.dest
  have descriptor : seedWrapperDescriptor (expandHashEntry s) = s.reg 2#5 := call.ctx.trans base
  have pc : (expandCopied s).pc = s.pc + 42#64 := by
    rw [copy.pc, head.pc, BitVec.add_assoc]
    rfl
  have memory := call.memory
  have offset : (expandHashEntry s).mem.read64 (s.reg 2#5 + 8#64) = 24#64 := by
    rw [memory]
    exact header_kept s seed inv ⟨1, by decide⟩
  have source : seedWrapperSource (expandHashEntry s) = s.reg 2#5 + 24#64 := by
    have ptr : (expandHashEntry s).reg 10#5 = s.reg 2#5 := descriptor
    rw [seedWrapperSource, ptr, offset]
  refine ⟨descriptor, call.dest.trans dst, call.stack.trans base, call.savedDst.trans dst, ?_, source, ?_, ?_, ?_⟩
  · rw [descriptor, memory]
    exact header_kept s seed inv ⟨2, by decide⟩
  · intro i
    rw [source, memory]
    exact seedSnapshot_bytes s seed inv i
  · exact call.link.trans ((congrArg (fun p : Addr => p + 8#64) pc).trans (by
      rw [BitVec.add_assoc]
      rfl))
  · exact call.target.trans ((congrArg (fun p : Addr => p - 3990#64) pc).trans (expandTargetOffset s.pc))

set_option maxRecDepth 8192 in
theorem expandHashEntry_encodes (s : CPU) (seed : Vector UInt8 32) (inv : ExpandSeedPlacement s seed) :
    Crypto.HMACSHA256.EncodedByteList (expandHashEntry s).mem ((expandHashEntry s).reg 10#5)
      (⟨56, 24, ⟨seed.toArray⟩⟩ : Crypto.Reference.ByteList) := by
  have entry := expandHashEntry_effect s seed inv
  have call := expandCall_effect (expandCopied s)
  have desc : (expandHashEntry s).reg 10#5 = s.reg 2#5 := entry.descriptor
  have headWord (i : Fin 3) :
      (expandHashEntry s).mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) = headerWord i.val :=
    (congrArg (fun (m : Arm64.Memory) => m.read64 (s.reg 2#5 + BitVec.ofNat 64 (8 * i.val))) call.memory).trans
      (header_kept s seed inv i)
  have bytesSize : (⟨seed.toArray⟩ : ByteArray).size = 32 := by simp [ByteArray.size]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [desc]
    simpa only [Nat.mul_zero, BitVec.add_zero] using headWord ⟨0, by decide⟩
  · rw [desc]
    exact headWord ⟨1, by decide⟩
  · change (expandHashEntry s).mem.read64 (seedWrapperDescriptor (expandHashEntry s) + 16#64) =
      BitVec.ofNat 64 (⟨seed.toArray⟩ : ByteArray).size
    rw [bytesSize]
    exact entry.len
  · intro j
    have inSeed : j.val < 32 := by
      have within : j.val < (⟨seed.toArray⟩ : ByteArray).size := j.isLt
      simpa only [bytesSize] using within
    have original := entry.seedBytes ⟨j.val, inSeed⟩
    rw [entry.source] at original
    change (expandHashEntry s).mem.read8 ((expandHashEntry s).reg 10#5 + BitVec.ofNat 64 (24 + j.val)) =
      (⟨seed.toArray⟩ : ByteArray)[j.val]!.toBitVec
    rw [desc, BitVec.ofNat_add, ← BitVec.add_assoc, original]
    rw [getElem!_pos (⟨seed.toArray⟩ : ByteArray) j.val j.isLt]
    rfl

set_option maxRecDepth 8192 in
theorem expandHashEntry_keepsOutside (s : CPU) (seed : Vector UInt8 32) (inv : ExpandSeedPlacement s seed) (p : Addr)
    (headerAway : 24 ≤ (p - s.reg 2#5).toNat) (copyAway : 32 ≤ (p - (s.reg 2#5 + 24#64)).toNat) :
    (expandHashEntry s).mem.cells p = s.mem.cells p := by
  let head := expandHeaderRun s
  let copied := expandCopied s
  have init := expandHeader_effect s
  have copy : PointSnapshot head copied 10#5 24 4 := seedSnapshot s seed inv
  have call := expandCall_effect copied
  rw [show (expandHashEntry s).mem = _ from call.memory, show copied.mem = _ from copy.memory,
    snapshotBase, show head.reg 2#5 = _ from init.stack]
  exact (writeWords_outside _ _ _ 4 _ copyAway).trans
    (by rw [show head.mem = _ from init.memory]; exact writeWords_outside _ _ _ 3 _ headerAway)


end Crypto.Ed25519.Expand.RISCV64
