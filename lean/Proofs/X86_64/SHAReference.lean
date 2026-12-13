import Proofs.X86_64.SHABlockLoop
import Proofs.ARM64.ImportedReferenceFold

namespace Crypto.X86_64.SHA

open X86 EthLib.Cryptography.Hash.Sha256
open Crypto.Reference.ByteLayout
open Crypto.Reference.WordModel (fin_foldl_ext)
open Crypto.ARM64.Imported (paddingBlockCount padded_block_count)

private theorem byteGet (a : ByteArray) (i : Nat) : a.get! i = a[i]! := by
  rcases a with ⟨arr⟩
  by_cases h : i < arr.size
  · rw [ByteArray.get!, getElem!_pos arr i h, getElem!_pos _ i h]
    rfl
  · rw [ByteArray.get!, getElem!_neg arr i h, getElem!_neg _ i h]

private def packBE (a b c d : UInt8) : BitVec 32 :=
  BitVec.ofNat 32 a.toNat <<< 24 ||| BitVec.ofNat 32 b.toNat <<< 16 |||
    BitVec.ofNat 32 c.toNat <<< 8 ||| BitVec.ofNat 32 d.toNat

private theorem inputWord_congr (a b : ByteArray) (off : Nat) (i : Nat) (hi : i + 3 < 64)
    (same : ∀ j, j < 64 → a[j]! = b[off + j]!) :
    Spec.inputWord a i = Spec.inputWord b (off + i) := by
  have h0 := same i (by omega)
  have h1 := same (i + 1) (by omega)
  have h2 := same (i + 2) (by omega)
  have h3 := same (i + 3) hi
  have congrBytes := congr (congr (congr (congrArg packBE h0) h1) h2) h3
  unfold Spec.inputWord
  simp only [Nat.add_assoc]
  exact congrBytes

private theorem inputWords_congr (a b : ByteArray) (off : Nat)
    (same : ∀ j, j < 64 → a[j]! = b[off + j]!) : Spec.inputWords a 0 = Spec.inputWords b off := by
  let fa : Fin 16 → BitVec 32 := fun i => Spec.inputWord a (0 + 4 * i.val)
  let fb : Fin 16 → BitVec 32 := fun i => Spec.inputWord b (off + 4 * i.val)
  have sameWords : fa = fb := by
    funext i
    have hi := i.isLt
    change Spec.inputWord a (0 + 4 * i.val) = Spec.inputWord b (off + 4 * i.val)
    rw [Nat.zero_add]
    exact inputWord_congr a b off (4 * i) (by omega) same
  exact congrArg Vector.ofFn sameWords

private theorem readByte_congr (f : Nat → BitVec 8) (bytes : ByteArray) (off : Nat)
    (reads : ∀ i : Fin 64, f i.val = (bytes.get! (off + i.val)).toBitVec) :
    Spec.inputWords ⟨(Array.range 64).map (fun i => UInt8.ofNat (f i).toNat)⟩ 0 =
      Spec.inputWords bytes off := by
  let arr := (Array.range 64).map fun i => UInt8.ofNat (f i).toNat
  let raw : ByteArray := ⟨arr⟩
  apply inputWords_congr raw bytes off
  intro j hj
  have hr : j < raw.size := by
    change j < arr.size
    simpa only [arr, Array.size_map, Array.size_range] using hj
  rw [getElem!_pos raw j hr]
  change arr[j]'hr = _
  rw [Array.getElem_map, Array.getElem_range]
  have atByte := reads ⟨j,hj⟩
  rw [byteGet] at atByte
  rw [atByte, UInt8.toNat_toBitVec, UInt8.ofNat_toNat]

private theorem blockAt_matches (m : Mem) (ptr : Val) (bytes : ByteArray) (off : Nat)
    (reads : ∀ i : Fin 64, m.read (ptr + BitVec.ofNat 64 i.val) = (bytes.get! (off + i.val)).toBitVec) :
    blockAt m ptr = Spec.inputWords bytes off :=
  readByte_congr (fun i => m.read (ptr + BitVec.ofNat 64 i)) bytes off reads

private theorem complete_matches (s : Cpu) (data : ByteArray)
    (input : ∀ i : Fin data.size,
      s.mem.read (s.regs.get .rdx + BitVec.ofNat 64 i.val) = (data.get! i.val).toBitVec)
    (i : Fin (data.size / 64)) :
    blockAt s.mem (s.regs.get .rdx + BitVec.ofNat 64 (64 * i.val)) =
      Spec.inputWords (implPaddedBytes data) (64 * i.val) := by
  apply blockAt_matches
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ii := i.isLt
  have jj := j.isLt
  have inside : 64 * i.val + j.val < data.size := by omega
  have insidePad : 64 * i.val + j.val < (implPaddedBytes data).size := by
    rw [size_implPaddedBytes_eq]
    omega
  rw [get!_implPaddedBytes_eq _ _ insidePad, if_pos inside]
  exact input ⟨_, inside⟩

private theorem padding_matches (s : Cpu) (data : ByteArray)
    (pad : ∀ i : Fin (64 * paddingBlockCount data),
      s.mem.read (s.regs.get .rsp + BitVec.ofNat 64 i.val) =
        ((implPaddedBytes data).get! (64 * (data.size / 64) + i.val)).toBitVec)
    (i : Fin (paddingBlockCount data)) :
    blockAt s.mem (s.regs.get .rsp + BitVec.ofNat 64 (64 * i.val)) =
      Spec.inputWords (implPaddedBytes data) (64 * (data.size / 64 + i.val)) := by
  apply blockAt_matches
  intro j
  have ii := i.isLt
  have jj := j.isLt
  have inside : 64 * i.val + j.val < 64 * paddingBlockCount data := by omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.add_assoc]
  exact pad ⟨_, inside⟩

private theorem pinned_blocks_fold (bytes : ByteArray) (initial : Spec.State) (count : Nat) :
    Spec.blocks bytes initial count = Fin.foldl count (fun state (i : Fin count) =>
      Spec.compression (Spec.inputWords bytes (64 * i.val)) state) initial := by
  induction count with
  | zero => rw [Spec.blocks, Fin.foldl_zero]
  | succ n ih =>
    rw [Spec.blocks, Fin.foldl_succ_last, ih]
    rfl

/-- The contents of the original payload area and the prepared stack tail
produce the exact state used by the pinned EthLib byte-oriented hash. -/
theorem prepared_state_reference (s : Cpu) (data : ByteArray) (bound : data.size < 2 ^ 61)
    (input : ∀ i : Fin data.size,
      s.mem.read (s.regs.get .rdx + BitVec.ofNat 64 i.val) = (data.get! i.val).toBitVec)
    (pad : ∀ i : Fin (64 * paddingBlockCount data),
      s.mem.read (s.regs.get .rsp + BitVec.ofNat 64 i.val) =
        ((implPaddedBytes data).get! (64 * (data.size / 64) + i.val)).toBitVec) :
    compressBlocks s.mem (s.regs.get .rsp) (paddingBlockCount data)
      (compressBlocks s.mem (s.regs.get .rdx) (data.size / 64) Spec.initial) =
      Spec.blocks (Spec.padded data) Spec.initial ((Spec.padded data).size / 64) := by
  let bytes := implPaddedBytes data
  have pinned : bytes = Spec.padded data := by
    unfold bytes implPaddedBytes
    exact pad_eq_spec data bound
  rw [← pinned, pinned_blocks_fold, show bytes.size / 64 = data.size / 64 + paddingBlockCount data
    from padded_block_count data, Fin.foldl_add, compressBlocks_eq_fold, compressBlocks_eq_fold]
  have complete := fin_foldl_ext (data.size / 64)
    (fun h i => Spec.compression (blockAt s.mem (s.regs.get .rdx + BitVec.ofNat 64 (64 * i.val))) h)
    (fun h i => Spec.compression (Spec.inputWords bytes (64 * i.val)) h) Spec.initial
    (fun h i => congrArg (fun B => Spec.compression B h) (complete_matches s data input i))
  rw [complete]
  apply fin_foldl_ext
  intro h i
  exact congrArg (fun B => Spec.compression B h) (padding_matches s data pad i)

theorem prepared_loops_reference (base : Val) (s : Cpu) (data : ByteArray)
    (bound : data.size < 2 ^ 61)
    (input : ∀ i : Fin data.size,
      s.mem.read (s.regs.get .rdx + BitVec.ofNat 64 i.val) = (data.get! i.val).toBitVec)
    (pad : ∀ i : Fin (64 * paddingBlockCount data),
      s.mem.read (s.regs.get .rsp + BitVec.ofNat 64 i.val) =
        ((implPaddedBytes data).get! (64 * (data.size / 64) + i.val)).toBitVec)
    (loaded : ImageLoaded base s) (running : s.stopped = false) (rip : s.rip = base + 0xd1)
    (branchExit : canonical (base + 0x37c) = true) (branchLoop : canonical (base + 0xd1) = true)
    (branchDigest : canonical (base + 0x38f) = true) (aligned : base.toNat % 16 = 0)
    (count : s.regs.get .r8 = BitVec.ofNat 64 (data.size / 64))
    (phase : s.regs.get .r11 = BitVec.ofNat 64 (paddingBlockCount data))
    (pool : s.regs.get .rax = base + BitVec.ofNat 64 (constantsOffset + 128))
    (mask : s.getXmm .x8 = shuffleMask)
    (first : s.getXmm .x1 = abef Spec.initial) (second : s.getXmm .x2 = cdgh Spec.initial) :
    let ref := Spec.blocks (Spec.padded data) Spec.initial ((Spec.padded data).size / 64)
    ∃ out, LoadedSteps base (preparedLoopsCode (data.size / 64) (paddingBlockCount data)) s out ∧
      out.rip = base + 0x38f ∧ out.stopped = false ∧ out.mem = s.mem ∧
      (∀ r, r ≠ .r8 → r ≠ .r11 → r ≠ .rdx → out.regs.get r = s.regs.get r) ∧
      out.getXmm .x8 = shuffleMask ∧ out.getXmm .x1 = abef ref ∧ out.getXmm .x2 = cdgh ref := by
  have padBound : 0 < paddingBlockCount data ∧ paddingBlockCount data < 2 ^ 64 := by
    unfold paddingBlockCount
    split <;> decide
  have run := prepared_loops base s (data.size / 64) (paddingBlockCount data) Spec.initial
    (by omega) padBound.2 padBound.1 loaded running rip branchExit branchLoop branchDigest aligned
    count phase pool mask first second
  rw [prepared_state_reference s data bound input pad] at run
  exact run

end Crypto.X86_64.SHA
