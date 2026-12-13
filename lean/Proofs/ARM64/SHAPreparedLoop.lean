import Proofs.ARM64.SHABlockLoop
import Proofs.ARM64.ImportedReferenceLayout

namespace Crypto.ARM64.SHA

open EthLib.Cryptography.Hash.Sha256
open Crypto.Reference.ByteLayout (implPaddedBytes paddedBlock)
open Crypto.Reference.WordModel (paddedSpecBlock paddedSpecFold toState compress H0_256 fin_foldl_ext)
open Crypto.ARM64.Imported (memoryBlock memoryBytes64 memoryBlock_reference memoryBlock_complete_reference
  paddingBlockCount paddingBlockCount_bounds padded_block_count)

private theorem compressBlocks_fold (m : Arm64.Memory) (ptr : BitVec 64) (h : Spec.State) (n : Nat) :
    compressBlocks m ptr h n = Fin.foldl n (fun h i =>
      Spec.compression (memoryBlock m (ptr + BitVec.ofNat 64 (64 * i.val))) h) h := by
  induction n generalizing ptr h with
  | zero => simp [compressBlocks]
  | succ n ih =>
    rw [compressBlocks, ih, Fin.foldl_succ]
    have step : (fun (h : Spec.State) (i : Fin n) =>
        Spec.compression (memoryBlock m (ptr + 64 + BitVec.ofNat 64 (64 * i.val))) h) =
        (fun h i => Spec.compression (memoryBlock m (ptr + BitVec.ofNat 64 (64 * i.succ.val))) h) := by
      funext h i
      have addr : ptr + 64 + BitVec.ofNat 64 (64 * i.val) =
          ptr + BitVec.ofNat 64 (64 * i.succ.val) := by
        change ptr + 64#64 + _ = _
        simp only [Fin.val_succ, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
        rw [BitVec.add_comm (64#64)]
      rw [addr]
    rw [step]
    simp

private theorem padding_block (s : Arm64.State) (data : ByteArray)
    (padding : ∀ i : Fin (64 * paddingBlockCount data),
      s.mem.read8 (s.sp + BitVec.ofNat 64 i.val) =
        ((implPaddedBytes data).get! (64 * (data.size / 64) + i.val)).toBitVec)
    (i : Fin (paddingBlockCount data)) :
    memoryBlock s.mem (s.sp + BitVec.ofNat 64 (64 * i.val)) =
      paddedSpecBlock data (data.size / 64 + i.val) := by
  have bytes : memoryBytes64 s.mem (s.sp + BitVec.ofNat 64 (64 * i.val)) =
      paddedBlock data (data.size / 64 + i.val) := by
    apply Vector.ext
    intro j hj
    simp only [memoryBytes64, paddedBlock, Vector.getElem_ofFn]
    apply UInt8.eq_of_toBitVec_eq
    have ih := i.isLt
    simpa only [BitVec.ofNat_add, BitVec.add_assoc, Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.add_assoc]
      using padding ⟨64 * i.val + j, by omega⟩
  exact (memoryBlock_reference _ _).trans (congrArg Crypto.Reference.WordModel.blockWords bytes)

theorem prepared_digest_reference (s : Arm64.State) (data : ByteArray)
    (input : ∀ i : Fin data.size,
      s.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val) = (data.get! i.val).toBitVec)
    (pad : ∀ i : Fin (64 * paddingBlockCount data),
      s.mem.read8 (s.sp + BitVec.ofNat 64 i.val) =
        ((implPaddedBytes data).get! (64 * (data.size / 64) + i.val)).toBitVec) :
    compressBlocks s.mem s.sp
      (compressBlocks s.mem (s.readReg64 .x2) Spec.initial (data.size / 64))
      (paddingBlockCount data) = toState (paddedSpecFold data ((implPaddedBytes data).size / 64)) := by
  rw [compressBlocks_fold, compressBlocks_fold, padded_block_count, paddedSpecFold, Fin.foldl_add]
  have full := fin_foldl_ext (data.size / 64)
    (fun h i => Spec.compression (memoryBlock s.mem (s.readReg64 .x2 + BitVec.ofNat 64 (64 * i.val))) h)
    (fun h i => Spec.compression (paddedSpecBlock data i.val) h) Spec.initial
    (fun h i => congrArg (fun block => Spec.compression block h) (memoryBlock_complete_reference s data input i))
  rw [full]
  have pads := fin_foldl_ext (paddingBlockCount data)
    (fun h i => Spec.compression (memoryBlock s.mem (s.sp + BitVec.ofNat 64 (64 * i.val))) h)
    (fun h i => Spec.compression (paddedSpecBlock data (data.size / 64 + i.val)) h)
    (Fin.foldl (data.size / 64) (fun h i => Spec.compression (paddedSpecBlock data i.val) h) Spec.initial)
    (fun h i => congrArg (fun block => Spec.compression block h) (padding_block s data pad i))
  rw [pads]
  have liftFold (n : Nat) (g : Fin n → Crypto.Reference.WordModel.Block)
      (init : Crypto.Reference.WordModel.Hash) :
      toState (Fin.foldl n (fun h i => compress h (g i)) init) =
        Fin.foldl n (fun h i => Spec.compression (g i) h) (toState init) := by
    induction n generalizing init with
    | zero => simp
    | succ n ih =>
      rw [Fin.foldl_succ, Fin.foldl_succ, ih]
      rfl
  rw [liftFold, liftFold]
  rfl

structure PhasesDone (base : BitVec 64) (s out : Arm64.State) (data : ByteArray) : Prop where
  pc : out.pc = base + 0x27c
  live : out.status = .Running
  mem : out.mem = s.mem
  stack : out.sp = s.sp
  stableGpr : ∀ r, r ≠ .x2 → r ≠ .x3 → r ≠ .x6 → r ≠ .x10 → out.readReg64 r = s.readReg64 r
  fpStatus : out.fpsr = s.fpsr
  vectors : PreservedVectors s out
  threadPointer : out.tpidrEl0 = s.tpidrEl0
  digest : (out.readVReg128 0, out.readVReg128 1) =
      pack (paddedSpecFold data ((implPaddedBytes data).size / 64))

set_option maxRecDepth 8192 in
theorem prepared_loops (base : BitVec 64) (s : Arm64.State) (data : ByteArray)
    (bound : data.size < 2 ^ 61)
    (code : (program base).CodeLoaded s.mem) (pc : s.pc = base + 0x90)
    (live : s.status = .Running) (count : s.readReg64 .x3 = BitVec.ofNat 64 (data.size / 64))
    (phase : s.readReg64 .x6 = BitVec.ofNat 64 (paddingBlockCount data))
    (key : s.readReg64 .x4 = base + 0x2a0)
    (initial : (s.readVReg128 0, s.readVReg128 1) = pack Spec.initial.words)
    (reads : ∀ j, j < data.size / 64 → s.mem.canRead (s.readReg64 .x2 + BitVec.ofNat 64 (64 * j)) 64 = true)
    (stackReads : ∀ j, j < paddingBlockCount data → s.mem.canRead (s.sp + BitVec.ofNat 64 (64 * j)) 64 = true)
    (input : ∀ i : Fin data.size,
      s.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val) = (data.get! i.val).toBitVec)
    (pad : ∀ i : Fin (64 * paddingBlockCount data),
      s.mem.read8 (s.sp + BitVec.ofNat 64 i.val) =
        ((implPaddedBytes data).get! (64 * (data.size / 64) + i.val)).toBitVec) :
    ∃ out, Arm64.Steps (program base) s out ∧ PhasesDone base s out data := by
  obtain ⟨a, first, full⟩ :=
    compression_loop base s (data.size / 64) Spec.initial (by omega) code pc live count key reads initial
  have codeA : (program base).CodeLoaded a.mem := by rw [full.mem]; exact code
  have nonzero : a.readReg64 .x6 ≠ 0#64 := by
    rw [full.phase, phase]
    unfold paddingBlockCount
    split <;> decide
  let b := paddingState base a
  have switch := padding_phase_loaded base a codeA full.live full.pc nonzero
  have bCount : b.readReg64 .x3 = BitVec.ofNat 64 (paddingBlockCount data) := by
    simp [b, paddingState, full.phase, phase]
  have bKey : b.readReg64 .x4 = base + 0x2a0 := by simp [b, paddingState, full.pool, key]
  have bSrc : b.readReg64 .x2 = s.sp := by simp [b, paddingState, full.stack]
  have bReads (j : Nat) (hj : j < paddingBlockCount data) :
      b.mem.canRead (b.readReg64 .x2 + BitVec.ofNat 64 (64 * j)) 64 = true := by
    rw [bSrc, show b.mem = a.mem from rfl, full.mem]
    exact stackReads j hj
  let state := compressBlocks s.mem (s.readReg64 .x2) Spec.initial (data.size / 64)
  obtain ⟨c, second, tail⟩ := compression_loop base b (paddingBlockCount data) state
    (by have := (paddingBlockCount_bounds data).2; omega) codeA rfl full.live bCount bKey bReads full.digest
  have stop : c.readReg64 .x6 = 0#64 := tail.phase.trans (by rfl)
  have codeC : (program base).CodeLoaded c.mem := by rw [tail.mem]; exact codeA
  have digest := phase_gate_loaded base c codeC tail.live tail.pc
  rw [if_pos stop] at digest
  refine ⟨c.setPC (base + 0x27c), chain first (chain switch (chain second digest)),
    ⟨rfl, tail.live, tail.mem.trans full.mem, tail.stack.trans full.stack, ?_,
      tail.fpStatus.trans full.fpStatus, tail.vectors.trans full.vectors,
      tail.threadPointer.trans full.threadPointer, ?_⟩⟩
  · intro r r2 r3 r6 r10
    refine (tail.stableGpr r r2 r3 r10).trans (?_ : b.readReg64 r = a.readReg64 r) |>.trans
      (full.stableGpr r r2 r3 r10)
    cases r with
    | sp | xzr => rfl
    | gpr i =>
      have h2 : i ≠ 2#5 := fun h => r2 (congrArg Arm64.Reg.gpr h)
      have h3 : i ≠ 3#5 := fun h => r3 (congrArg Arm64.Reg.gpr h)
      have h6 : i ≠ 6#5 := fun h => r6 (congrArg Arm64.Reg.gpr h)
      simp [b, paddingState, Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.RegFile.read, Arm64.RegFile.write, h2, h3, h6]
  · change (c.readVReg128 0, c.readVReg128 1) = _
    rw [tail.digest, bSrc, show b.mem = a.mem from rfl, full.mem,
      show state = _ from rfl, prepared_digest_reference s data input pad]
    rfl

end Crypto.ARM64.SHA
