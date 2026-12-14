import Proofs.AES128CTR.X86BitsliceIO

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

structure BitsliceLiterals (base : Val) (mem : Mem) : Prop where
  bits : ∀ i : Fin 3, mem.readSize .q (base + BitVec.ofNat 64 (bitMaskOffset i)) = swapMask i
  bytes : ∀ i : Fin 12, mem.readSize .q (base + BitVec.ofNat 64 (byteMaskOffset i)) = (byteSwapAt i).mask

structure BitsliceBranches (base : Val) : Prop where
  bitStart : canonical (base + BitVec.ofNat 64 (bitsliceOffset + 0x177)) = true
  storeStart : canonical (base + BitVec.ofNat 64 (bitsliceOffset + 0x54c)) = true

def beforeTranspose (s : Cpu) : Cpu :=
  let tested := execute (testDirection false) s
  if s.regs.get .rsi = 0#64 then tested else execute (byteSequenceCode true 12) tested

def afterTranspose (s : Cpu) : Cpu :=
  let tested := execute (testDirection true) s
  if s.regs.get .rsi = 0#64 then execute (byteSequenceCode false 12) tested else tested

def BitslicePreserved (s t : Cpu) : Prop :=
  ∀ r, r ≠ .rax → (∀ i : Fin 8, r ≠ transposeRegister i) → t.regs.get r = s.regs.get r

theorem BitslicePreserved.trans {s t u : Cpu} (a : BitslicePreserved s t) (b : BitslicePreserved t u) :
    BitslicePreserved s u := fun r scratch lane => (b r scratch lane).trans (a r scratch lane)

theorem before_transpose_effect (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (bitsliceOffset + 0x2a))
    (branches : BitsliceBranches base) (literals : BitsliceLiterals base s.mem) :
    let out := beforeTranspose s
    transposeWords out = (if s.regs.get .rsi = 0#64 then transposeWords s else transposeBytes (transposeWords s)) ∧
    BitslicePreserved s out ∧ out.mem = s.mem ∧ out.rip = base + BitVec.ofNat 64 (bitsliceOffset + 0x177) ∧ out.ms = none := by
  let tested := execute (testDirection false) s
  have canonical : canonical (s.rip + 0x14d#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact branches.bitStart
  obtain ⟨position, regs, mem, status⟩ := direction_test_effect s false live canonical
  have words : transposeWords tested = transposeWords s := by funext i; unfold transposeWords; rw [regs]
  unfold beforeTranspose
  dsimp only
  by_cases forward : s.regs.get .rsi = 0#64
  · simp only [if_pos forward]
    refine ⟨words, fun r _ _ => congrArg (fun rs : Regs => rs.get r) regs, mem, ?_, status⟩
    rw [position, if_pos (by simp [forward]), pc, BitVec.add_assoc]
    rfl
  · simp only [if_neg forward]
    have testedAt : tested.rip = base + BitVec.ofNat 64 (bitsliceOffset + (if true then 0x33 else 0x408)) := by
      rw [position, if_neg (by simp [forward]), pc, BitVec.add_assoc]
      rfl
    have masks (j : Fin 12) : tested.mem.readSize .q (base + BitVec.ofNat 64 (byteMaskOffset j)) = (byteSwapAt j).mask := by
      rw [mem]
      exact literals.bytes j
    obtain ⟨value, kept, outMem, endPC, endLive⟩ := byte_sequence_effect tested base true 12 (by decide) status testedAt masks
    refine ⟨?_, fun r a b => (kept r a b).trans (congrArg (fun rs : Regs => rs.get r) regs), outMem.trans mem, ?_, endLive⟩
    · rw [value, words]
      rfl
    · rw [endPC, testedAt, BitVec.add_assoc]
      rfl

theorem after_transpose_effect (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (bitsliceOffset + 0x3ff))
    (branches : BitsliceBranches base) (literals : BitsliceLiterals base s.mem) :
    let out := afterTranspose s
    transposeWords out = (if s.regs.get .rsi = 0#64 then transposeBytes (transposeWords s) else transposeWords s) ∧
    BitslicePreserved s out ∧ out.mem = s.mem ∧ out.rip = base + BitVec.ofNat 64 (bitsliceOffset + 0x54c) ∧ out.ms = none := by
  let tested := execute (testDirection true) s
  have canonical : canonical (s.rip + 0x14d#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact branches.storeStart
  obtain ⟨position, regs, mem, status⟩ := direction_test_effect s true live canonical
  have words : transposeWords tested = transposeWords s := by funext i; unfold transposeWords; rw [regs]
  unfold afterTranspose
  dsimp only
  by_cases forward : s.regs.get .rsi = 0#64
  · simp only [if_pos forward]
    have testedAt : tested.rip = base + BitVec.ofNat 64 (bitsliceOffset + (if false then 0x33 else 0x408)) := by
      rw [position, if_neg (by simp [forward]), pc, BitVec.add_assoc]
      rfl
    have masks (j : Fin 12) : tested.mem.readSize .q (base + BitVec.ofNat 64 (byteMaskOffset j)) = (byteSwapAt j).mask := by
      rw [mem]
      exact literals.bytes j
    obtain ⟨value, kept, outMem, endPC, endLive⟩ := byte_sequence_effect tested base false 12 (by decide) status testedAt masks
    refine ⟨?_, fun r a b => (kept r a b).trans (congrArg (fun rs : Regs => rs.get r) regs), outMem.trans mem, ?_, endLive⟩
    · rw [value, words]
      rfl
    · rw [endPC, testedAt, BitVec.add_assoc]
      rfl
  · simp only [if_neg forward]
    refine ⟨words, fun r _ _ => congrArg (fun rs : Regs => rs.get r) regs, mem, ?_, status⟩
    rw [position, if_pos (by simp [forward]), pc, BitVec.add_assoc]
    rfl

def transformBitslice (s : Cpu) : Cpu := afterTranspose (execute (bitSequenceCode 8) (beforeTranspose s))

theorem transform_bitslice_effect (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (bitsliceOffset + 0x2a))
    (branches : BitsliceBranches base) (literals : BitsliceLiterals base s.mem) :
    let out := transformBitslice s
    transposeWords out = (if s.regs.get .rsi = 0#64 then bitslice (transposeWords s) else unbitslice (transposeWords s)) ∧
    BitslicePreserved s out ∧ out.mem = s.mem ∧ out.rip = base + BitVec.ofNat 64 (bitsliceOffset + 0x54c) ∧ out.ms = none := by
  let before := beforeTranspose s
  let bits := execute (bitSequenceCode 8) before
  obtain ⟨words, regs, mem, firstPC, firstLive⟩ := before_transpose_effect s base live pc branches literals
  have masks (j : Fin 3) : before.mem.readSize .q (base + BitVec.ofNat 64 (bitMaskOffset j)) = swapMask j := by
    rw [mem]
    exact literals.bits j
  obtain ⟨value, kept, bitMem, bitPC, bitLive⟩ := bit_sequence_effect before base 8 (by decide) firstLive firstPC masks
  have bitImage : transposeWords bits = fun j => transposeBits (transposeWords before j) := by
    funext j
    simpa only [if_pos j.isLt] using value j
  have endPC : bits.rip = base + BitVec.ofNat 64 (bitsliceOffset + 0x3ff) := by
    rw [bitPC, firstPC, BitVec.add_assoc]
    rfl
  have allLiterals : BitsliceLiterals base bits.mem := by rw [bitMem, mem]; exact literals
  obtain ⟨last, frame, outMem, outPC, outLive⟩ := after_transpose_effect bits base bitLive endPC branches allLiterals
  have rsi : ∀ i : Fin 8, GPR.rsi ≠ transposeRegister i := by decide +kernel
  have mode : bits.regs.get .rsi = s.regs.get .rsi := (kept .rsi (by decide) rsi).trans (regs .rsi (by decide) rsi)
  refine ⟨?_, regs.trans ((show BitslicePreserved before bits from kept).trans frame), outMem.trans (bitMem.trans mem), outPC, outLive⟩
  change transposeWords (afterTranspose bits) = _
  rw [last, mode, bitImage, words]
  split <;> rfl

def executeBitsliceCore (s : Cpu) : Cpu := execute storeBitsliceResult (transformBitslice (execute loadBitsliceArguments s))

theorem bitslice_core_effect (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (bitsliceOffset + 8))
    (branches : BitsliceBranches base) (literals : BitsliceLiterals base s.mem) :
    let decoded := fun i : Fin 8 => s.mem.readSize .q (laneAddress (s.regs.get .rdi) i)
    let packed := if s.mem.readSize .q (s.regs.get .rsi) = 0#64 then bitslice decoded else unbitslice decoded
    let out := executeBitsliceCore s
    out.mem = writeLanes s.mem (s.regs.get .rdi) packed (List.finRange 8) ∧
      (∀ r, r ≠ .rax → r ≠ .rsi → (∀ i : Fin 8, r ≠ transposeRegister i) → out.regs.get r = s.regs.get r) ∧ out.rip = base + BitVec.ofNat 64 (bitsliceOffset + 0x56d) ∧ out.ms = none ∧ out.regs.get .rax = 0#64 := by
  let loaded := execute loadBitsliceArguments s
  let packed := transformBitslice loaded
  obtain ⟨words, regs, mem, atTest, active, mode⟩ := load_bitslice_arguments_effect s live
  have position : loaded.rip = base + BitVec.ofNat 64 (bitsliceOffset + 0x2a) := by
    rw [atTest, pc, BitVec.add_assoc]
    rfl
  have masks : BitsliceLiterals base loaded.mem := by rw [mem]; exact literals
  obtain ⟨value, kept, data, cursor, running⟩ := transform_bitslice_effect loaded base active position branches masks
  obtain ⟨memory, stored, next, status, cleared⟩ := store_bitslice_result_effect packed running
  have outsidePointer : ∀ i : Fin 8, GPR.rdi ≠ transposeRegister i := by decide +kernel
  have pointer : packed.regs.get .rdi = s.regs.get .rdi := (kept .rdi (by decide) outsidePointer).trans (regs .rdi (by decide) outsidePointer)
  dsimp only
  unfold executeBitsliceCore
  refine ⟨?_, ?_, ?_, status, cleared⟩
  · rw [memory, data, mem, pointer, value, words, mode]
  · intro r temp arg outside
    change (execute storeBitsliceResult packed).regs.get r = _
    rw [stored r temp]
    exact (kept r temp outside).trans (regs r arg outside)
  · rw [next, cursor, BitVec.add_assoc]
    rfl

end Crypto.AES128CTR.X86_64
