import Proofs.Keccak256.RISCV64Entry
import Proofs.Keccak256.RISCV64Tail
import Proofs.Keccak256.RISCV64Zeroing
import Proofs.Keccak256.RISCV64Padding
import Proofs.Keccak256.LaneBytes

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.ARM64.Imported (address_delta cells_write8_outside write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte writeWords_outside read64_eq_of_cells)
open EthLib.Cryptography.Hash.Keccak
open EthLib.Base (byteAtOrZero)

def tailCode (remaining : Nat) : List Op :=
  tailSetup ++ zeroPrefix .tail 17 ++ [tailCopySetup] ++ copyPrefix remaining ++ [copyGuard] ++ paddingCode

def scratchAddress (cpu : CPU) : Addr := cpu.reg 2#5 + 200#64

def TailOutside (frame p : Addr) : Prop :=
  136 ≤ (p - (frame + 200#64)).toNat ∧
    8 ≤ (p - (frame + 408#64)).toNat ∧ 8 ≤ (p - (frame + 416#64)).toNat

structure TailEntry (base : Addr) (cpu : CPU) (message : ByteArray) : Prop where
  pc : cpu.pc = base + 0x34#64
  remaining : cpu.reg 6#5 = BitVec.ofNat 64 (message.size % RATE_256)
  rate : cpu.reg 28#5 = 136#64
  bytes : ∀ i < message.size % RATE_256,
    cpu.mem.read8 (cpu.reg 7#5 + BitVec.ofNat 64 i) =
      (byteAtOrZero message (RATE_256 * (message.size / RATE_256) + i)).toBitVec
  apart : ∀ i < message.size % RATE_256,
    136 ≤ (cpu.reg 7#5 + BitVec.ofNat 64 i - scratchAddress cpu).toNat

structure TailExit (base : Addr) (cpu out : CPU) (message : ByteArray) : Prop where
  pc : out.pc = base + 0x8a#64
  stack : out.reg 2#5 = cpu.reg 2#5
  source : out.reg 7#5 = scratchAddress cpu
  rate : out.reg 28#5 = 136#64
  words : ∀ i < 17, out.mem.read64 (wordAddress (scratchAddress cpu) i) = (finalLane message i).toBitVec
  remaining : out.mem.read64 (cpu.reg 2#5 + 408#64) = 136#64
  last : out.mem.read64 (cpu.reg 2#5 + 416#64) = 1#64
  outside : ∀ p, TailOutside (cpu.reg 2#5) p → out.mem.cells p = cpu.mem.cells p

private theorem byte_distance (base : Addr) {offset : Nat} (fit : offset < 2^64) :
    (base + BitVec.ofNat 64 offset - base).toNat = offset := by
  rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

private theorem buffer_away (frame : Addr) {i : Nat} (inside : i < 136) {slot : Nat}
    (after : 336 ≤ slot) (limit : slot + 8 < 2^64) (k : Fin 8) :
    frame + 200#64 + BitVec.ofNat 64 i ≠ frame + BitVec.ofNat 64 slot + BitVec.ofNat 64 k.val := by
  intro hit
  have equality := congrArg (fun p : Addr => (p - frame).toNat) hit
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at equality
  change (frame + BitVec.ofNat 64 (200 + i) - frame).toNat =
    (frame + BitVec.ofNat 64 (slot + k.val) - frame).toNat at equality
  rw [byte_distance frame (by omega), byte_distance frame (by have := k.isLt; omega)] at equality
  omega

private theorem tail_setup_run (cpu : CPU) :
    runRoundCode [tailCopySetup] cpu = tailCopySetup.step cpu := rfl

attribute [local irreducible] runRoundCode

theorem tail_fragments : checkFragment 0x34 tailSetup = true ∧
    checkFragment 0x48 [tailCopySetup] = true ∧ checkFragment 0x62 paddingCode = true := by decide +kernel

def tailInitial (cpu : CPU) : CPU := runRoundCode tailSetup cpu

def tailCopyStart (cpu : CPU) : CPU :=
  tailCopySetup.step (runRoundCode (zeroPrefix .tail 17) (tailInitial cpu))

def tailFilled (cpu : CPU) (n : Nat) : CPU :=
  runRoundCode (copyPrefix n ++ [copyGuard]) (tailCopyStart cpu)

structure TailStages (base : Addr) (cpu : CPU) (n : Nat) : Prop where
  zeroReady : ZeroReady .tail base (tailInitial cpu) 0
  zeroBuffer : (tailInitial cpu).reg 29#5 = scratchAddress cpu
  clearedPC : (runRoundCode (zeroPrefix .tail 17) (tailInitial cpu)).pc = base + 0x48#64
  copyPC : (tailCopyStart cpu).pc = base + 0x4a#64
  copyIndex : (tailCopyStart cpu).reg 5#5 = 0#64
  copySize : (tailCopyStart cpu).reg 6#5 = BitVec.ofNat 64 n
  copyFrom : (tailCopyStart cpu).reg 7#5 = cpu.reg 7#5
  copyBuffer : (tailCopyStart cpu).reg 29#5 = scratchAddress cpu
  filledPC : (tailFilled cpu n).pc = base + 0x62#64
  copiedSize : (tailFilled cpu n).reg 6#5 = BitVec.ofNat 64 n
  copiedBuffer : (tailFilled cpu n).reg 29#5 = scratchAddress cpu
  copiedFrame : (tailFilled cpu n).reg 2#5 = cpu.reg 2#5


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5500000 in
theorem prepare_tail {base : Addr} (cpu : CPU) (message : ByteArray) (entry : TailEntry base cpu message) :
    TailExit base cpu (runRoundCode (tailCode (message.size % RATE_256)) cpu) message ∧
      AddressPath base cpu (tailCode (message.size % RATE_256)) ∧ TailStages base cpu (message.size % RATE_256) := by
  let rem := message.size % RATE_256
  let frame := cpu.reg 2#5
  let buffer := scratchAddress cpu
  have short : rem < 136 := Nat.mod_lt _ (by decide)
  obtain ⟨pc0, buf0, idx0, sp0, limit0, src0, rate0, mem0⟩ := tailSetup_effect base cpu entry.pc
  let initial := runRoundCode tailSetup cpu
  let cleared := runRoundCode (zeroPrefix .tail 17) initial
  have zeroReady : ZeroReady .tail base initial 0 := ⟨pc0, idx0, rate0.trans entry.rate⟩
  obtain ⟨zeroExit, buf, zeroed, zeroPath⟩ := zero_prefix .tail base initial zeroReady 17 (by decide)
  have initialMem : initial.mem = cpu.mem := mem0
  have initialBuf : initial.reg 29#5 = buffer := buf0
  have memClear : cleared.mem = writeWords cpu.mem buffer (fun _ => 0#64) 17 := by
    change cleared.mem = writeWords initial.mem (initial.reg 29#5) (fun _ => 0#64) 17 at zeroed
    rw [initialMem, initialBuf] at zeroed
    exact zeroed
  have codeExit : cleared.pc = base + 0x48#64 := zeroExit.pc
  let copyStart := tailCopySetup.step cleared
  have copySetup : copyStart = (cleared.advance 2).put 5#5 0#64 := by
    simp [copyStart, tailCopySetup, Op.step, HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      show cleared.reg 0#5 = 0#64 from rfl]
  have setupKeeps (r : Crypto.RISCV64.Reg) (other : r ≠ 5#5) :
      copyStart.reg r = cleared.reg r := by
    rw [copySetup, Crypto.RISCV64.reg_put, if_neg other]
    split
    · next zero => subst r; rfl
    · exact Crypto.RISCV64.reg_advance _ _ _
  have copyIndex : copyStart.reg 5#5 = 0#64 := by
    rw [copySetup]
    simp (config := { decide := true })
  have copyPc : copyStart.pc = base + 0x4a#64 := by
    rw [copySetup, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, codeExit, BitVec.add_assoc]
    rfl
  have copySize : copyStart.reg 6#5 = BitVec.ofNat 64 rem :=
    (setupKeeps 6#5 (by decide)).trans
      ((zeroPrefix_saves .tail 6#5 (by decide) 17 initial).trans (limit0.trans entry.remaining))
  have copyFrom : copyStart.reg 7#5 = cpu.reg 7#5 :=
    (setupKeeps 7#5 (by decide)).trans ((zeroPrefix_saves .tail 7#5 (by decide) 17 initial).trans src0)
  have copyBuffer : copyStart.reg 29#5 = buffer := (setupKeeps 29#5 (by decide)).trans (buf.trans buf0)
  have copyMemory : copyStart.mem = writeWords cpu.mem buffer (fun _ => 0#64) 17 := by
    rw [copySetup, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance]
    exact memClear
  have separated (i : Nat) (inside : i < rem) :
      136 ≤ (copyStart.reg 7#5 + BitVec.ofNat 64 i - copyStart.reg 29#5).toNat := by
    rw [copyFrom, copyBuffer]
    exact entry.apart i inside
  let filled := runRoundCode (copyPrefix rem ++ [copyGuard]) copyStart
  obtain ⟨copiedPc, copiedBytes, copiedFrame, copyPath⟩ :=
    copy_tail base copyStart rem short copyPc copyIndex copySize separated
  have filledSize : filled.reg 6#5 = BitVec.ofNat 64 rem := by
    unfold filled
    rw [runRoundCode_append, runRoundCode_register _ _ _]
    · exact (copyPrefix_saves 6#5 (by decide) rem copyStart).trans copySize
    · intro op member
      have same : op = copyGuard := by simpa using member
      subst op
      decide
  have filledFrame : filled.reg 2#5 = frame := by
    unfold filled
    rw [runRoundCode_append, runRoundCode_register _ _ _]
    · exact (copyPrefix_saves 2#5 (by decide) rem copyStart).trans ((setupKeeps 2#5 (by decide)).trans
        ((zeroPrefix_saves .tail 2#5 (by decide) 17 initial).trans sp0))
    · intro op member
      have same : op = copyGuard := by simpa using member
      subst op
      decide
  have filledRate : filled.reg 28#5 = 136#64 := by
    unfold filled
    rw [runRoundCode_append, runRoundCode_register _ _ _]
    · exact (copyPrefix_saves 28#5 (by decide) rem copyStart).trans ((setupKeeps 28#5 (by decide)).trans
        ((zeroPrefix_saves .tail 28#5 (by decide) 17 initial).trans (rate0.trans entry.rate)))
    · intro op member
      have same : op = copyGuard := by simpa using member
      subst op
      decide
  have filledBuffer : filled.reg 29#5 = buffer := by
    unfold filled
    rw [runRoundCode_append, runRoundCode_register _ _ _]
    · exact (copyPrefix_saves 29#5 (by decide) rem copyStart).trans copyBuffer
    · intro op member
      have same : op = copyGuard := by simpa using member
      subst op
      decide
  obtain ⟨finalPC, finalSP, finalSource, finalRate, finalMemory⟩ :=
    padding_effect base filled rem copiedPc filledSize
  let ready := runRoundCode paddingCode filled
  let marked := paddingBytes filled.mem buffer rem
  have effects : ready.mem = (marked.write64 (frame + 408#64) 136#64).write64 (frame + 416#64) 1#64 := by
    simpa only [filledFrame, filledBuffer, marked] using finalMemory
  have prefixBytes (i : Nat) (inside : i < 136) :
      filled.mem.read8 (buffer + BitVec.ofNat 64 i) =
        (byteAtOrZero message (RATE_256 * (message.size / RATE_256) + i)).toBitVec := by
    by_cases fromInput : i < rem
    · have copied := copiedBytes i fromInput
      rw [copyBuffer, copyFrom] at copied
      rw [copied, copyMemory]
      rw [← entry.bytes i fromInput]
      simp only [Arm64.Memory.read8, writeWords_outside cpu.mem buffer (fun _ => 0#64) 17
        (cpu.reg 7#5 + BitVec.ofNat 64 i) (entry.apart i fromInput)]
    · have out := copiedFrame (buffer + BitVec.ofNat 64 i)
      have distance := byte_distance buffer (by omega : i < 2^64)
      have unchanged : filled.mem.cells (buffer + BitVec.ofNat 64 i) =
          copyStart.mem.cells (buffer + BitVec.ofNat 64 i) :=
        out (by rw [copyBuffer, distance]; omega)
      have clearedByte := writeWords_byte cpu.mem buffer (fun _ => 0#64) 17 (i / 8)
        ⟨i % 8, by omega⟩ (by omega) (by decide)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at clearedByte
      have zero : filled.mem.read8 (buffer + BitVec.ofNat 64 i) = 0#8 := by
        have read : filled.mem.read8 (buffer + BitVec.ofNat 64 i) =
            copyStart.mem.read8 (buffer + BitVec.ofNat 64 i) := by
          simp only [Arm64.Memory.read8, unchanged]
        rw [read, copyMemory]
        simpa only [BitVec.extractLsb'_zero] using clearedByte
      have outside : ¬ RATE_256 * (message.size / RATE_256) + i < message.size := by
        have division := Nat.div_add_mod message.size RATE_256
        change ¬ RATE_256 * (message.size / RATE_256) + i < message.size
        change ¬ i < message.size % RATE_256 at fromInput
        omega
      simpa only [byteAtOrZero, dif_neg outside] using zero
  have outputWords (i : Nat) (inside : i < 17) :
      ready.mem.read64 (wordAddress buffer i) = (finalLane message i).toBitVec := by
    apply finalLane_bits
    intro k
    have small : 8 * i + k.val < 136 := by have := k.isLt; omega
    have pastCount (j : Fin 8) :
        buffer + BitVec.ofNat 64 (8 * i + k.val) ≠ frame + 408#64 + BitVec.ofNat 64 j.val :=
      buffer_away frame small (by decide : 336 ≤ 408) (by decide) j
    have pastLast (j : Fin 8) :
        buffer + BitVec.ofNat 64 (8 * i + k.val) ≠ frame + 416#64 + BitVec.ofNat 64 j.val :=
      buffer_away frame small (by decide : 336 ≤ 416) (by decide) j
    rw [wordAddress_byte, effects,
      Crypto.ARM64.Imported.read8_write64_outside_ne _ _ _ _ pastLast,
      Crypto.ARM64.Imported.read8_write64_outside_ne _ _ _ _ pastCount,
      paddingBytes_read _ _ short small, prefixBytes _ small]
    rw [Nat.add_assoc]
    rfl
  have completed : runRoundCode (tailCode rem) cpu = ready := by
    simp only [tailCode, ready, filled, copyStart, cleared, initial, runRoundCode_append, tail_setup_run]
  have path : AddressPath base cpu (tailCode rem) := by
    have head : AddressPath base cpu tailSetup := fragment_path tail_fragments.1 entry.pc
    have start : AddressPath base cleared [tailCopySetup] := fragment_path tail_fragments.2.1 codeExit
    have close : AddressPath base filled paddingCode := fragment_path tail_fragments.2.2 copiedPc
    unfold tailCode
    rw [List.append_assoc (tailSetup ++ zeroPrefix .tail 17 ++ [tailCopySetup])]
    refine (((head.append zeroPath).append ?_).append ?_).append ?_
    · rw [runRoundCode_append]; exact start
    · simp only [runRoundCode_append, tail_setup_run]; exact copyPath
    · have atEnd : AddressPath base (runRoundCode [copyGuard]
          (runRoundCode (copyPrefix rem) copyStart)) paddingCode := by
        have eq : filled = _ := runRoundCode_append _ _ _
        rw [eq] at close
        exact close
      simp only [runRoundCode_append, tail_setup_run]
      exact atEnd
  refine ⟨?_, path, ⟨zeroReady, buf0, codeExit, copyPc, copyIndex, copySize, copyFrom, copyBuffer,
    copiedPc, filledSize, filledBuffer, filledFrame⟩⟩
  rw [completed]
  refine ⟨finalPC, finalSP.trans filledFrame, finalSource.trans filledBuffer, finalRate.trans filledRate,
    outputWords, ?_, ?_, ?_⟩
  · rw [effects]
    have apart (i j : Fin 8) :
        frame + 408#64 + BitVec.ofNat 64 i.val ≠ frame + 416#64 + BitVec.ofNat 64 j.val :=
      wordAddress_ne_of_bounds (by decide : 51 < 2^61) (by decide : 52 < 2^61)
        (by decide : 51 ≠ 52) i j
    change ((marked.write64 (frame + 408#64) 136#64).write64 (frame + 416#64) 1#64).read64
      (frame + 408#64) = _
    rw [readWord_write_outside _ _ _ _ apart, readWord_write_same]
  · rw [effects, readWord_write_same]
  · intro p outside
    rw [effects, write64_cells_outside _ _ _ _ outside.2.2, write64_cells_outside _ _ _ _ outside.2.1]
    have notMarker (i : Nat) (small : i < 136) : p ≠ buffer + BitVec.ofNat 64 i := by
      intro hit
      have tooFar := outside.1
      change 136 ≤ (p - buffer).toNat at tooFar
      rw [hit, byte_distance buffer (by omega : i < 2^64)] at tooFar
      omega
    unfold marked paddingBytes
    rw [cells_write8_outside _ _ _ _ (notMarker 135 (by decide)), cells_write8_outside _ _ _ _ (notMarker _ short)]
    have same := copiedFrame p (by rw [copyBuffer]; exact Nat.le_trans (by omega) outside.1)
    rw [same, copyMemory, writeWords_outside _ _ _ _ _ outside.1]

end Crypto.Keccak256.RISCV64
