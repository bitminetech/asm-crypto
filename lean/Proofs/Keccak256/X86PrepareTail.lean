import Proofs.Keccak256.X86Tail
import Proofs.Keccak256.X86Block
import Proofs.HMACSHA256.EncodedByteList
import Mathlib.Data.List.Basic

namespace Crypto.Keccak256.X86_64

open X86
open EthLib.Cryptography.Hash.Keccak
open EthLib.Base (byteAtOrZero)
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_byte read64_eq_of_cells)
open Crypto.ARM64.Imported (address_delta cells_write8_outside write64_cells_outside)
open Crypto.Keccak256.RISCV64 (paddingBytes paddingBytes_read)
open Crypto.HMACSHA256.X86_64 (storeWord storeSteps copyByte copySteps copySteps_prefix copy_done copy_done_register)

def tailCode (remaining : Nat) : List Instr :=
  tailZeroSetup ++ List.replicate 18 storeWord ++ tailCopySetup ++ List.replicate (remaining + 1) copyByte ++ suffixCode

private theorem run_append (a b : List Instr) (cpu : Cpu) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

theorem run_stores (cpu : Cpu) (n : Nat) :
    runRoundCode (List.replicate n storeWord) cpu = storeSteps cpu n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_add, run_append, ih]
    rfl

theorem run_copies (cpu : Cpu) (n : Nat) :
    runRoundCode (List.replicate n copyByte) cpu = copySteps cpu n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_add, run_append, ih]
    rfl

theorem repeated_path {base : Val} {cpu : Cpu} {i : Instr} {offset : Nat}
    (valid : offset < 2^64) (decoded : decodeAt offset = some i) (n : Nat)
    (stay : ∀ k < n, (runRoundCode (List.replicate k i) cpu).rip = base + BitVec.ofNat 64 offset) :
    AddressPath base cpu (List.replicate n i) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_add]
    exact (ih (fun k earlier => stay k (by omega))).append
      (.step (stay n (by omega)) valid decoded (.nil _))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 19000000 in
theorem tail_fragments :
    checkFragment 102 tailZeroSetup = true ∧ checkFragment 120 tailCopySetup = true ∧
      checkFragment 138 suffixCode = true := by decide +kernel

structure TailEntry (base : Val) (cpu : Cpu) (message : ByteArray) : Prop where
  pc : cpu.rip = base + 102#64
  live : cpu.ms = none
  df : cpu.flags.df = false
  count : cpu.mem.readSize .q (cpu.regs.get .rsp + 408#64) = BitVec.ofNat 64 (message.size % RATE_256)
  bytes : ∀ i < message.size % RATE_256, cpu.mem.read (cpu.regs.get .rsi + BitVec.ofNat 64 i) =
      (byteAtOrZero message (RATE_256 * (message.size / RATE_256) + i)).toBitVec
  separated : ∀ i < message.size % RATE_256,
    136 ≤ (cpu.regs.get .rsi + BitVec.ofNat 64 i - (cpu.regs.get .rsp + 200#64)).toNat

structure TailExit (base : Val) (cpu out : Cpu) (message : ByteArray) : Prop where
  pc : out.rip = base + 189#64
  live : out.ms = none
  df : out.flags.df = false
  stack : out.regs.get .rsp = cpu.regs.get .rsp
  source : out.regs.get .rsi = cpu.regs.get .rsp + 200#64
  count : out.mem.readSize .q (cpu.regs.get .rsp + 408#64) = 136#64
  last : out.mem.readSize .q (cpu.regs.get .rsp + 416#64) = 1#64
  words : ∀ i < 17, out.mem.readSize .q (wordAddress (cpu.regs.get .rsp + 200#64) i) = (finalLane message i).toBitVec
  exterior : ∀ p, 136 ≤ (p - (cpu.regs.get .rsp + 200#64)).toNat →
    16 ≤ (p - (cpu.regs.get .rsp + 408#64)).toNat → out.mem.read p = cpu.mem.read p

private theorem distance {n : Nat} (fits : n < 2^64) (base : Val) :
    (base + BitVec.ofNat 64 n - base).toNat = n := by
  rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]

def tailInitial (cpu : Cpu) : Cpu := runRoundCode tailZeroSetup cpu

def tailCleared (cpu : Cpu) : Cpu := storeSteps (tailInitial cpu) 18

def tailCopyStart (cpu : Cpu) : Cpu := runRoundCode tailCopySetup (tailCleared cpu)

def tailCopied (cpu : Cpu) (count : Nat) : Cpu := copySteps (tailCopyStart cpu) (count + 1)

structure TailStages (cpu : Cpu) (count : Nat) : Prop where
  zeroLive : (tailInitial cpu).ms = none
  zeroDf : (tailInitial cpu).flags.df = false
  zeroDest : (tailInitial cpu).regs.get .rdi = cpu.regs.get .rsp + 200#64
  zeroCount : (tailInitial cpu).regs.get .rcx = 17#64
  zeroValue : (tailInitial cpu).regs.get .rax = 0#64
  clearedLive : (tailCleared cpu).ms = none
  clearedStack : (tailCleared cpu).regs.get .rsp = cpu.regs.get .rsp
  copyLive : (tailCopyStart cpu).ms = none
  copyDf : (tailCopyStart cpu).flags.df = false
  copyDest : (tailCopyStart cpu).regs.get .rdi = cpu.regs.get .rsp + 200#64
  copyFrom : (tailCopyStart cpu).regs.get .rsi = cpu.regs.get .rsi
  copyCount : (tailCopyStart cpu).regs.get .rcx = BitVec.ofNat 64 count
  copiedLive : (tailCopied cpu count).ms = none
  copiedStack : (tailCopied cpu count).regs.get .rsp = cpu.regs.get .rsp
  copiedCount : (tailCopied cpu count).mem.readSize .q ((tailCopied cpu count).regs.get .rsp + 408#64) =
    BitVec.ofNat 64 count


attribute [local irreducible] runRoundCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem prepare_tail {base : Val} (cpu : Cpu) (msg : ByteArray) (entry : TailEntry base cpu msg) :
    TailExit base cpu (runRoundCode (tailCode (msg.size % RATE_256)) cpu) msg ∧
      AddressPath base cpu (tailCode (msg.size % RATE_256)) ∧ TailStages cpu (msg.size % RATE_256) := by
  let remaining := msg.size % RATE_256
  let start := RATE_256 * (msg.size / RATE_256)
  let frame := cpu.regs.get .rsp
  let scratch := frame + 200#64
  have short : remaining < 136 := Nat.mod_lt _ (by decide)
  have fits : remaining < 2^64 := by omega
  let p := runRoundCode tailZeroSetup cpu
  obtain ⟨zeroAt, zeroLive, zeroDf, zeroMem, zeroSP, zeroRSI, zeroDest, zeroCount, zeroReg⟩ := tail_zero_ready cpu entry.live
  let z := storeSteps p 18
  obtain ⟨zeroedAt, zeroedLive, zeroedFlags, zeroedRegs, zeroedMem⟩ :=
    zero_done p 17 (by decide) zeroLive (zeroDf.trans entry.df) zeroCount zeroReg
  have zStack : z.regs.get .rsp = frame := (zeroedRegs .rsp (by decide) (by decide)).trans zeroSP
  have zSource : z.regs.get .rsi = cpu.regs.get .rsi := (zeroedRegs .rsi (by decide) (by decide)).trans zeroRSI
  have cleared : byteView z.mem = writeWords (byteView cpu.mem) scratch (fun _ => 0#64) 17 := by
    rw [show byteView z.mem = _ from zeroedMem, zeroDest, zeroMem]
  have outsideZero (a : Val) (outside : 136 ≤ (a - scratch).toNat) : z.mem.read a = cpu.mem.read a := by
    rw [← byteView_read, ← byteView_read, cleared]
    unfold Arm64.Memory.read8
    rw [writeWords_outside _ _ _ 17 _ outside]
  have readCount : z.mem.readSize .q (frame + 408#64) = BitVec.ofNat 64 remaining := by
    rw [← entry.count, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro k
    change some (none, z.mem.read _) = some (none, cpu.mem.read _)
    rw [outsideZero _ (by
      change 136 ≤ (frame + 408#64 + BitVec.ofNat 64 k.val - (frame + 200#64)).toNat
      have e : frame + 408#64 + BitVec.ofNat 64 k.val = scratch + BitVec.ofNat 64 (208 + k.val) := by
        rw [BitVec.ofNat_add]
        change frame + 408#64 + BitVec.ofNat 64 k.val =
          (frame + 200#64) + (208#64 + BitVec.ofNat 64 k.val)
        rw [← BitVec.add_assoc (frame + 200#64), BitVec.add_assoc frame 200#64,
          show (200#64 : Val) + 208#64 = 408#64 from rfl]
      rw [e, distance (by have := k.isLt; omega)]; omega)]
  let c := runRoundCode tailCopySetup z
  have cEffect : c = _ := tail_copy_ready z zeroedLive
  have cp : c.regs.get .rsp = frame := by
    rw [cEffect]; simp (config := { decide := true }) [Regs.get_set_ne, zStack]
  have src : c.regs.get .rsi = cpu.regs.get .rsi := by
    rw [cEffect]; simp (config := { decide := true }) [Regs.get_set_ne, zSource]
  have dest : c.regs.get .rdi = scratch := by
    rw [cEffect]; simp (config := { decide := true }) [Regs.get_set_ne, zStack, scratch]
  have count : c.regs.get .rcx = BitVec.ofNat 64 remaining := by
    rw [cEffect]; simp [zStack, readCount]
  have live : c.ms = none := by rw [cEffect]; exact zeroedLive
  have direction : c.flags.df = false := by rw [cEffect]; exact (congrArg Flags.df zeroedFlags).trans (zeroDf.trans entry.df)
  have cm : c.mem = z.mem := by rw [cEffect]
  have apart (i : Nat) (within : i < remaining) :
      remaining ≤ (c.regs.get .rsi + BitVec.ofNat 64 i - c.regs.get .rdi).toNat := by
    rw [src, dest]
    exact Nat.le_trans (by omega) (entry.separated i within)
  let d := copySteps c (remaining + 1)
  obtain ⟨atSuffix, copiedLive, copiedFlags, copiedBytes, copiedOutside⟩ :=
    copy_done c remaining live direction count fits apart
  have stack : d.regs.get .rsp = frame :=
    (copy_done_register c remaining live direction count fits apart .rsp (by decide) (by decide) (by decide)).trans cp
  have readOutside (a : Val) (outside : 136 ≤ (a - scratch).toNat) : d.mem.read a = cpu.mem.read a := by
    rw [copiedOutside a (by rw [dest]; omega), cm]
    exact outsideZero a outside
  have countAfter : d.mem.readSize .q (d.regs.get .rsp + 408#64) = BitVec.ofNat 64 remaining := by
    rw [stack, ← readCount, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro k
    have atByte : (frame + 408#64 + BitVec.ofNat 64 k.val - scratch).toNat = 208 + k.val := by
      have eq : frame + 408#64 + BitVec.ofNat 64 k.val = scratch + BitVec.ofNat 64 (208 + k.val) := by
        rw [BitVec.ofNat_add]
        change frame + 408#64 + BitVec.ofNat 64 k.val =
          (frame + 200#64) + (208#64 + BitVec.ofNat 64 k.val)
        rw [← BitVec.add_assoc (frame + 200#64), BitVec.add_assoc frame 200#64,
          show (200#64 : Val) + 208#64 = 408#64 from rfl]
      rw [eq, distance (by have := k.isLt; omega)]
    change some (none, d.mem.read _) = some (none, z.mem.read _)
    rw [copiedOutside _ (by rw [dest, atByte]; omega), cm]
  have beforePad (i : Nat) (inside : i < 136) :
      d.mem.read (scratch + BitVec.ofNat 64 i) = (byteAtOrZero msg (start + i)).toBitVec := by
    by_cases copied : i < remaining
    · rw [← dest, copiedBytes i copied, src, cm, outsideZero _ (entry.separated i copied)]
      exact entry.bytes i copied
    · rw [copiedOutside _ (by rw [dest, distance (by omega)]; omega), cm, ← byteView_read, cleared]
      have zero := writeWords_byte (byteView cpu.mem) scratch (fun _ => 0#64) 17
        (i / 8) ⟨i % 8, Nat.mod_lt _ (by decide)⟩ (by omega) (by decide)
      have equal : 8 * (i / 8) + i % 8 = i := by omega
      have notIn : ¬start + i < msg.size := by
        have h : start + remaining = msg.size := Nat.div_add_mod _ _
        omega
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, equal, BitVec.extractLsb'_zero, byteAtOrZero, dif_neg notIn] using zero
  let out := runRoundCode suffixCode d
  obtain ⟨outPC, outLive, outDf, outStack, outSource, written⟩ := suffix_effect d remaining short copiedLive countAfter
  have result : byteView out.mem =
      ((paddingBytes (byteView d.mem) scratch remaining).write64 (frame + 408#64) 136#64).write64
        (frame + 416#64) 1#64 := by simpa [stack, scratch] using written
  have selectors : out.mem.readSize .q (frame + 408#64) = 136#64 ∧
      out.mem.readSize .q (frame + 416#64) = 1#64 := by
    rw [byteView_read64, byteView_read64, result]
    constructor
    · rw [readWord_write_outside _ _ _ _ (show ∀ k l : Fin 8, frame + 408#64 + BitVec.ofNat 64 k.val ≠
          frame + 416#64 + BitVec.ofNat 64 l.val from wordAddress_ne_of_bounds (stack := frame)
            (i := 51) (j := 52) (by decide) (by decide) (by decide)), readWord_write_same]
    · exact readWord_write_same _ _ _
  have initPC : p.rip = base + 117#64 := by
    rw [zeroAt, entry.pc, BitVec.add_assoc]
    rfl
  have zeroPC : z.rip = base + 120#64 := by
    rw [zeroedAt, initPC, BitVec.add_assoc]
    rfl
  have copyPC : c.rip = base + 136#64 := by
    rw [cEffect]
    change z.rip + 16#64 = _
    rw [zeroPC, BitVec.add_assoc]
    rfl
  have suffixPC : d.rip = base + 138#64 := by
    rw [atSuffix, copyPC, BitVec.add_assoc]
    rfl
  have startPath : AddressPath base cpu tailZeroSetup := fragment_path tail_fragments.1 entry.pc zeroLive
  have zeroPath : AddressPath base p (List.replicate 18 storeWord) := repeated_path (by decide) zero_decoded.2 18
    (fun k i => by
      rw [run_stores, (zero_prefix p 17 k (by omega) (by decide) zeroLive
        (zeroDf.trans entry.df) zeroCount zeroReg).rip, initPC])
  have startCopy : AddressPath base z tailCopySetup := fragment_path tail_fragments.2.1 zeroPC live
  have copyOpcode : decodeAt 136 = some copyByte := by decide +kernel
  have copyPath : AddressPath base c (List.replicate (remaining + 1) copyByte) :=
    repeated_path (by decide) copyOpcode (remaining + 1) (fun k i => by
      rw [run_copies, (copySteps_prefix c remaining k live direction count fits apart (by omega)).rip, copyPC])
  have suffixPath : AddressPath base d suffixCode := fragment_path tail_fragments.2.2 suffixPC outLive
  have path : AddressPath base cpu (tailCode remaining) := by
    unfold tailCode
    refine (((startPath.append zeroPath).append ?_).append ?_).append ?_
    · simp only [run_append, run_stores]; exact startCopy
    · simp only [run_append, run_stores]; exact copyPath
    · simp only [run_append, run_stores, run_copies]; exact suffixPath
  refine ⟨?_, path, ⟨zeroLive, zeroDf.trans entry.df, zeroDest, zeroCount, zeroReg, zeroedLive, zStack,
    live, direction, dest, src, count, copiedLive, stack, countAfter⟩⟩
  simp only [tailCode, run_append, run_stores, run_copies]
  refine ⟨?_, outLive, outDf.trans ((congrArg Flags.df copiedFlags).trans direction), outStack.trans stack,
    outSource.trans (congrArg (· + 200#64) stack), selectors.1, selectors.2, ?_, ?_⟩
  · rw [outPC, atSuffix, cEffect, zeroedAt, zeroAt, entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  · intro i inside
    rw [byteView_read64]
    apply finalLane_bits
    intro k
    rw [wordAddress_byte, result]
    have within : 8 * i + k.val < 136 := by have := k.isLt; omega
    have separate (offset : Nat) (atMeta : offset = 408 ∨ offset = 416) :
        8 ≤ (scratch + BitVec.ofNat 64 (8 * i + k.val) - (frame + BitVec.ofNat 64 offset)).toNat := by
      have eq : scratch + BitVec.ofNat 64 (8 * i + k.val) - (frame + BitVec.ofNat 64 offset) =
          BitVec.ofNat 64 (200 + (8 * i + k.val)) - BitVec.ofNat 64 offset := by
        change frame + BitVec.ofNat 64 200 + BitVec.ofNat 64 (8 * i + k.val) -
          (frame + BitVec.ofNat 64 offset) = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Crypto.ARM64.Imported.bv_add_sub_add_left]
      rw [eq, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rcases atMeta with rfl | rfl <;> omega
    unfold Arm64.Memory.read8
    rw [write64_cells_outside _ _ _ _ (separate 416 (.inr rfl)),
      write64_cells_outside _ _ _ _ (separate 408 (.inl rfl))]
    change (paddingBytes (byteView d.mem) scratch remaining).read8 _ = _
    rw [paddingBytes_read _ _ short within, byteView_read, beforePad _ within, Nat.add_assoc]
    rfl
  · intro a outside metadata
    change 16 ≤ (a - (frame + 408#64)).toNat at metadata
    rw [← byteView_read, result]
    have keepOne : 8 ≤ (a - (frame + 416#64)).toNat := by
      have eq : frame + 416#64 = (frame + 408#64) + BitVec.ofNat 64 8 := by rw [BitVec.add_assoc]; rfl
      rw [eq, copy_offset_distance _ _ 8 (by omega)]
      omega
    have different (i : Nat) (inside : i < 136) : a ≠ scratch + BitVec.ofNat 64 i := by
      intro same
      rw [same, distance (by omega)] at outside
      omega
    unfold Arm64.Memory.read8
    rw [write64_cells_outside _ _ _ _ keepOne, write64_cells_outside _ _ _ _
        (Nat.le_trans (by decide : 8 ≤ 16) metadata),
      paddingBytes, cells_write8_outside _ _ _ _ (different 135 (by decide)),
      cells_write8_outside _ _ _ _ (different remaining short)]
    exact readOutside _ outside

end Crypto.Keccak256.X86_64
