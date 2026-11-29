import Proofs.Keccak256.X86Final
import Proofs.Keccak256.X86Retirement
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.Keccak256.X86_64

open X86
open EthLib.Cryptography.Hash.Keccak
open EthLib.Base (byteAtOrZero)
open Crypto.X86_64 (byteView byteView_read byteView_read64 byteView_write64 savedReg)
open Crypto.ARM64.Imported (address_delta memoryBytes32 read8_of_cell)
open Crypto.HMACSHA256 (EncodedByteList copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset enteredFrame frame_saved_word frame_saved_outside
  storeWord storeSteps store64_outside)

def frameBase (cpu : Cpu) : Val := cpu.regs.get .rsp - 488#64

def payloadStart (cpu : Cpu) (message : Crypto.Reference.ByteList) : Val :=
  cpu.regs.get .rdi + BitVec.ofNat 64 message.offset

structure CallEntry (base : Val) (cpu : Cpu) (message : Crypto.Reference.ByteList) : Prop where
  ip : cpu.rip = base
  live : cpu.ms = none
  direction : cpu.flags.df = false
  input : EncodedByteList (byteView cpu.mem) (cpu.regs.get .rdi) message
  fits : message.bytes.size < 2^64
  headerOutside : ∀ i : Fin 24, 488 ≤ (cpu.regs.get .rdi + BitVec.ofNat 64 i.val - frameBase cpu).toNat
  inputOutside : ∀ i < message.bytes.size, 488 ≤ (payloadStart cpu message + BitVec.ofNat 64 i - frameBase cpu).toNat
  table : ∀ i : Fin ROUNDS, cpu.mem.readSize .q (wordAddress (base + 0x700#64) i.val) = RC[i].toBitVec
  tableOutside : ∀ i : Fin ROUNDS, ∀ k : Fin 8,
    488 ≤ (wordAddress (base + 0x700#64) i.val + BitVec.ofNat 64 k.val - frameBase cpu).toNat
  guardTarget : canonical (base + 189#64) = true
  absorbTarget : canonical (base + 0xbf#64) = true
  loopTarget : canonical (base + 77#64) = true
  roundTarget : canonical (base + 0xf5#64) = true

def initializeCode : List Instr := prologue ++ header ++ zeroSetup ++ List.replicate 26 storeWord

def zeroStarted (cpu : Cpu) : Cpu := runRoundCode zeroSetup (runRoundCode header (entered cpu))

structure InitializationStages (cpu : Cpu) : Prop where
  live : (zeroStarted cpu).ms = none
  df : (zeroStarted cpu).flags.df = false
  address : (zeroStarted cpu).regs.get .rdi = frameBase cpu
  count : (zeroStarted cpu).regs.get .rcx = 25#64
  value : (zeroStarted cpu).regs.get .rax = 0#64


set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem entry_exit_fragments :
    checkFragment 0 (prologue ++ header ++ zeroSetup) = true ∧ checkFragment 1727 exitCode = true := by
  decide +kernel

private theorem run_append (a b : List Instr) (cpu : Cpu) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

theorem savedBase_at (cpu : Cpu) : savedBase cpu = frameBase cpu + 440#64 := by
  unfold savedBase frameBase
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem frame_range {frame p : Val} {off : Nat} (within : off ≤ 496)
    (outside : off + 8 ≤ (p - frame).toNat) : 8 ≤ (p - (frame + BitVec.ofNat 64 off)).toNat := by
  rw [copy_offset_distance _ _ off (by omega)]
  omega

private theorem entered_exterior (cpu : Cpu) (p : Val) (outside : 488 ≤ (p - frameBase cpu).toNat) :
    (entered cpu).mem.read p = cpu.mem.read p := by
  have limit : 48 ≤ (p - savedBase cpu).toNat := by
    rw [savedBase_at, show (440#64 : Val) = BitVec.ofNat 64 440 from rfl, copy_offset_distance _ _ 440 (by omega)]
    omega
  exact frame_saved_outside .entry cpu p limit

private theorem header_memory (cpu : Cpu) {frame : Val} (stack : cpu.regs.get .rsp = frame)
    (m : Mem) (effect : m = ((((savedDigest cpu).writeSize .q (cpu.regs.get .rsp + 400#64)
      (cpu.regs.get .rdi + cpu.mem.readSize .q (cpu.regs.get .rdi + 8#64))).writeSize .q
      (cpu.regs.get .rsp + 408#64) (cpu.mem.readSize .q (cpu.regs.get .rdi + 16#64))).writeSize .q
        (cpu.regs.get .rsp + 416#64) 0#64)) :
    let old := byteView cpu.mem
    byteView m =
      ((((old.write64 (wordAddress frame 53) (cpu.regs.get .rsi)).write64
        (wordAddress frame 50) (cpu.regs.get .rdi + cpu.mem.readSize .q (cpu.regs.get .rdi + 8#64))).write64
        (wordAddress frame 51) (cpu.mem.readSize .q (cpu.regs.get .rdi + 16#64))).write64
          (wordAddress frame 52) 0#64) := by
  simp only [effect, savedDigest, byteView_write64, stack]
  rfl

private theorem same_word_written {frame : Val} (m : Arm64.Memory) (n j : Nat) (value : Val)
    (nFit : n < 2^61) (jFit : j < 2^61) :
    (m.write64 (wordAddress frame j) value).read64 (wordAddress frame n) =
      if n = j then value else m.read64 (wordAddress frame n) := by
  split
  next same => subst j; exact readWord_write_same _ _ _
  next different => exact readWord_write_outside _ _ _ _ (wordAddress_ne_of_bounds nFit jFit different)

attribute [local irreducible] runRoundCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6200000 in
theorem initialize_call {base : Val} (cpu : Cpu) (message : Crypto.Reference.ByteList)
    (entry : CallEntry base cpu message) :
    let out := runRoundCode initializeCode cpu
    FullBlockEntry base (frameBase cpu) (payloadStart cpu message) (cpu.regs.get .rsi) message.bytes out 0 ∧
    (∀ p, 432 ≤ (p - frameBase cpu).toNat → out.mem.read p = (entered cpu).mem.read p) ∧
      AddressPath base cpu initializeCode ∧ InitializationStages cpu := by
  let enteredCpu := entered cpu
  obtain ⟨entryStack, pc, live, df, messagePtr⟩ := prologue_registers cpu .rdi (by decide)
  have stack : enteredCpu.regs.get .rsp = frameBase cpu := entryStack
  have outputPtr := (prologue_registers cpu .rsi (by decide)).2.2.2.2
  have enteredLive : enteredCpu.ms = none := live.trans entry.live
  have readableHdr (slot : Fin 2) (k : Fin 8) :
      488 ≤ (enteredCpu.regs.get .rdi + BitVec.ofNat 64 (8 * (slot.val + 1)) +
        BitVec.ofNat 64 k.val - (frameBase cpu)).toNat := by
    have room := slot.isLt
    have byte := k.isLt
    rw [messagePtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.headerOutside ⟨8 * (slot.val + 1) + k.val, by omega⟩
  have readSaved (slot : Fin 2) :
      (savedDigest enteredCpu).readSize .q (enteredCpu.regs.get .rdi + BitVec.ofNat 64 (8 * (slot.val + 1))) =
       enteredCpu.mem.readSize .q (enteredCpu.regs.get .rdi + BitVec.ofNat 64 (8 * (slot.val + 1))) := by
    apply same_word_bytes
    intro k
    unfold savedDigest
    rw [stack]
    exact store64_outside _ _ _ _ (frame_range (by decide : 424 ≤ 496)
      (Nat.le_trans (by decide) (readableHdr slot k)))
  have encoded (slot : Fin 2) :
      enteredCpu.mem.readSize .q (enteredCpu.regs.get .rdi + BitVec.ofNat 64 (8 * (slot.val + 1))) =
       cpu.mem.readSize .q (cpu.regs.get .rdi + BitVec.ofNat 64 (8 * (slot.val + 1))) := by
    have addr : enteredCpu.regs.get .rdi = cpu.regs.get .rdi := messagePtr
    rw [← addr]
    exact same_word_bytes fun k => entered_exterior cpu _ (readableHdr slot k)
  have offsetWord : enteredCpu.mem.readSize .q (enteredCpu.regs.get .rdi + 8#64) =
      cpu.mem.readSize .q (cpu.regs.get .rdi + 8#64) := encoded 0
  have lengthWord : enteredCpu.mem.readSize .q (enteredCpu.regs.get .rdi + 16#64) =
      cpu.mem.readSize .q (cpu.regs.get .rdi + 16#64) := encoded 1
  let withHeader := runRoundCode header enteredCpu
  obtain ⟨headerPC, headerLive, headerDf, headerSP, written⟩ :=
    header_effect enteredCpu enteredLive (readSaved 0) (readSaved 1)
  have headerMemory := header_memory enteredCpu stack withHeader.mem written
  change byteView withHeader.mem =
    ((((byteView enteredCpu.mem).write64 (wordAddress (frameBase cpu) 53) (enteredCpu.regs.get .rsi)).write64
      (wordAddress (frameBase cpu) 50) (enteredCpu.regs.get .rdi + enteredCpu.mem.readSize .q (enteredCpu.regs.get .rdi + 8#64))).write64
      (wordAddress (frameBase cpu) 51) (enteredCpu.mem.readSize .q (enteredCpu.regs.get .rdi + 16#64))).write64
        (wordAddress (frameBase cpu) 52) 0#64 at headerMemory
  let ready := runRoundCode zeroSetup withHeader
  obtain ⟨zeroPC, zeroLive, zeroDf, zeroSP, zeroDest, zeroCount, zeroReg, zeroMem⟩ :=
    zero_setup_effect withHeader headerLive
  let out := storeSteps ready 26
  obtain ⟨clearPC, clearLive, clearFlags, clearRegs, clearMem⟩ :=
    zero_done ready 25 (by decide) zeroLive (zeroDf.trans (headerDf.trans (df.trans entry.direction))) zeroCount zeroReg
  have sp : out.regs.get .rsp = (frameBase cpu) :=
    (clearRegs .rsp (by decide) (by decide)).trans (zeroSP.trans (headerSP.trans stack))
  have cleared : byteView out.mem = writeWords (byteView withHeader.mem) (frameBase cpu) (fun _ => 0#64) 25 := by
    rw [show byteView out.mem = _ from clearMem, zeroDest, zeroMem, headerSP, stack]
  have keep (p : Val) (outside : 432 ≤ (p - frameBase cpu).toNat) : out.mem.read p = enteredCpu.mem.read p := by
    rw [← byteView_read, ← byteView_read, cleared]
    apply read8_of_cell
    rw [writeWords_outside _ _ _ 25 _ (by omega), headerMemory]
    rw [Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
        (outside_word_of_distance (by decide : 52 < 2^61) (by omega)),
      Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
        (outside_word_of_distance (by decide : 51 < 2^61) (by omega)),
      Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
        (outside_word_of_distance (by decide : 50 < 2^61) (by omega)),
      Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
        (outside_word_of_distance (by decide : 53 < 2^61) (by omega))]
  have readControl (slot : Nat) (range : 50 ≤ slot) (fit : slot < 54) :
      out.mem.readSize .q (wordAddress (frameBase cpu) slot) = withHeader.mem.readSize .q (wordAddress (frameBase cpu) slot) := by
    rw [byteView_read64, byteView_read64, cleared]
    exact read64_eq_of_cells _ (fun k => writeWords_outside _ _ _ 25 _
      (by rw [wordAddress_distance _ (by omega)]; omega))
  have still (p : Val) (outside : 488 ≤ (p - frameBase cpu).toNat) : out.mem.read p = cpu.mem.read p :=
    (keep p (by omega)).trans (entered_exterior cpu p outside)
  have zeroAt : ready.rip = base + 74#64 := by
    rw [zeroPC, headerPC, pc, entry.ip]
    simp only [BitVec.add_assoc]
    rfl
  have entryPart : AddressPath base cpu (prologue ++ header ++ zeroSetup) :=
    fragment_path entry_exit_fragments.1 (by simpa using entry.ip) (by
      simp only [run_append, prologue_effect cpu entry.live]
      exact zeroLive)
  have zeroPart : AddressPath base ready (List.replicate 26 storeWord) := repeated_path (by decide) zero_decoded.1 26
    (fun k hi => by
      rw [run_stores, (zero_prefix ready 25 k (by omega) (by decide) zeroLive
        (zeroDf.trans (headerDf.trans (df.trans entry.direction))) zeroCount zeroReg).rip, zeroAt])
  have path : AddressPath base cpu initializeCode := by
    unfold initializeCode
    refine entryPart.append ?_
    simp only [run_append, prologue_effect cpu entry.live]
    exact zeroPart
  simp only [initializeCode, run_append, prologue_effect cpu entry.live, run_stores]
  refine ⟨⟨?_, clearLive, (congrArg Flags.df clearFlags).trans (zeroDf.trans (headerDf.trans (df.trans entry.direction))),
    sp, ?_, ?_, ?_, ?_, ?_, fun i hi => Nat.le_trans (by decide) (entry.inputOutside i hi),
    ?_, fun i k => Nat.le_trans (by decide) (entry.tableOutside i k), ?_,
    entry.guardTarget, entry.absorbTarget, entry.loopTarget, entry.roundTarget⟩, keep, path,
    ⟨zeroLive, zeroDf.trans (headerDf.trans (df.trans entry.direction)),
      zeroDest.trans (headerSP.trans stack), zeroCount, zeroReg⟩⟩
  · rw [clearPC, zeroPC, headerPC, pc, entry.ip]
    simp only [BitVec.add_assoc]
    rfl
  · change out.mem.readSize .q (wordAddress (frameBase cpu) 50) = _
    rw [readControl 50 (by decide) (by decide), byteView_read64, headerMemory]
    simp only [same_word_written _ 50 52 _ (by decide) (by decide), same_word_written _ 50 51 _ (by decide) (by decide),
      same_word_written _ 50 50 _ (by decide) (by decide), show 50 ≠ 52 by decide, show 50 ≠ 51 by decide,
      if_false, if_true, offsetWord]
    rw [show enteredCpu.regs.get .rdi = _ from messagePtr, byteView_read64, entry.input.offset]
    simp [payloadStart]
  · change out.mem.readSize .q (wordAddress (frameBase cpu) 51) = _
    rw [readControl 51 (by decide) (by decide), byteView_read64, headerMemory]
    simp only [same_word_written _ 51 52 _ (by decide) (by decide), same_word_written _ 51 51 _ (by decide) (by decide),
      show 51 ≠ 52 by decide, if_false, if_true, lengthWord, byteView_read64, entry.input.count, Nat.mul_zero, Nat.sub_zero]
  · change out.mem.readSize .q (wordAddress (frameBase cpu) 52) = _
    rw [readControl 52 (by decide) (by decide), byteView_read64, headerMemory, readWord_write_same]
  · change out.mem.readSize .q (wordAddress (frameBase cpu) 53) = _
    rw [readControl 53 (by decide) (by decide), byteView_read64, headerMemory]
    simp only [same_word_written _ 53 52 _ (by decide) (by decide), same_word_written _ 53 51 _ (by decide) (by decide),
      same_word_written _ 53 50 _ (by decide) (by decide), same_word_written _ 53 53 _ (by decide) (by decide),
      show 53 ≠ 52 by decide, show 53 ≠ 51 by decide, show 53 ≠ 50 by decide, if_false, if_true]
    exact outputPtr
  · intro i hi
    rw [still _ (entry.inputOutside i hi), ← byteView_read]
    have byte := entry.input.bytes ⟨i, hi⟩
    change (byteView cpu.mem).read8 (cpu.regs.get .rdi + BitVec.ofNat 64 (message.offset + i)) =
      message.bytes[i]!.toBitVec at byte
    rw [getElem!_pos message.bytes i hi] at byte
    simpa only [payloadStart, BitVec.add_assoc, ← BitVec.ofNat_add, byteAtOrZero, dif_pos hi] using byte
  · intro i
    rw [← entry.table i]
    exact same_word_bytes fun k => still _ (entry.tableOutside i k)
  · rw [afterBlocks_zero]
    apply stateLane_ext
    intro i hi
    have zero : State.zero = ofLanes (fun _ => 0) := rfl
    simp only [zero, lanes, stateLane_ofLanes _ hi, readWord, byteView_read64]
    change UInt64.ofBitVec ((byteView out.mem).read64 (wordAddress (frameBase cpu) i)) = 0
    have uninitialized := writeWords_word (byteView withHeader.mem) (frameBase cpu) (fun _ => 0#64) 25 i hi (by decide)
    rw [cleared, show (writeWords (byteView withHeader.mem) (frameBase cpu) (fun _ => 0#64) 25).read64
      (wordAddress (frameBase cpu) i) = 0#64 from uninitialized]
    rfl

def callCode (code : List Instr) (message : ByteArray) : List Instr :=
  initializeCode ++ fullBlocksCode code (message.size / RATE_256) ++
    finalBlockCode code (message.size % RATE_256) ++ exitCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem decoded_call_matches {base : Val} {code : List Instr} (identified : roundCode = some code)
    (cpu : Cpu) (message : Crypto.Reference.ByteList) (entry : CallEntry base cpu message)
    (digestApart : ∀ i < 496, 32 ≤ (frameBase cpu + BitVec.ofNat 64 i - cpu.regs.get .rsi).toNat)
    (target : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true) :
    let out := runRoundCode (callCode code message.bytes) cpu
    out.regs.get .rax = 0#64 ∧ out.regs.get .rsp = cpu.regs.get .rsp + 8#64 ∧
      out.rip = cpu.mem.readSize .q (cpu.regs.get .rsp) ∧ out.ms = none ∧ out.flags.df = false ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = cpu.regs.get (savedReg i)) ∧
      memoryBytes32 (byteView out.mem) (cpu.regs.get .rsi) = (keccak256 message.bytes).map UInt8.toBitVec ∧
      (∀ p, 488 ≤ (p - frameBase cpu).toNat → 32 ≤ (p - cpu.regs.get .rsi).toNat →
        out.mem.read p = cpu.mem.read p) ∧ AddressPath base cpu (callCode code message.bytes) := by
  let dest := cpu.regs.get .rsi
  obtain ⟨start, initOutside, entryPath, _⟩ := initialize_call cpu message entry
  obtain ⟨rest, loopOutside, loopPath⟩ := run_full_blocks identified _ message.bytes entry.fits start
    (message.bytes.size / RATE_256) (Nat.le_refl _)
  obtain ⟨startExit, live, df, stack, digestPtr, state, lastOutside, lastPath, _⟩ := run_final identified _ message.bytes rest
  let last := runRoundCode (finalBlockCode code (message.bytes.size % RATE_256))
    (runRoundCode (fullBlocksCode code (message.bytes.size / RATE_256)) (runRoundCode initializeCode cpu))
  have readOutside (p : Val) (outside : 432 ≤ (p - frameBase cpu).toNat) : last.mem.read p = (entered cpu).mem.read p :=
    (lastOutside p (by omega)).trans ((loopOutside p (by omega)).trans (initOutside p outside))
  have inputSP : frameBase cpu + 488#64 = cpu.regs.get .rsp := by simp [frameBase, BitVec.sub_add_cancel]
  have entryRet : last.mem.readSize .q (frameBase cpu + 488#64) = cpu.mem.readSize .q (cpu.regs.get .rsp) := by
    rw [← inputSP]
    apply same_word_bytes
    intro k
    have distant : 488 ≤ (frameBase cpu + 488#64 + BitVec.ofNat 64 k.val - (frameBase cpu)).toNat := by
      change 488 ≤ (wordAddress (frameBase cpu) 61 + BitVec.ofNat 64 k.val - (frameBase cpu)).toNat
      rw [wordAddress_distance _ (by decide)]
      omega
    exact (readOutside _ (by omega)).trans (entered_exterior cpu _ distant)
  have sepDigest (i : Fin 4) (k : Fin 8) :
      32 ≤ (wordAddress (last.regs.get .rsp) i.val + BitVec.ofNat 64 k.val -
        last.mem.readSize .q (last.regs.get .rsp + 424#64)).toNat := by
    rw [stack, digestPtr, wordAddress_byte]
    exact digestApart _ (by have := i.isLt; have := k.isLt; omega)
  have sepRet (k : Fin 8) :
      32 ≤ (last.regs.get .rsp + 488#64 + BitVec.ofNat 64 k.val -
        last.mem.readSize .q (last.regs.get .rsp + 424#64)).toNat := by
    rw [stack, digestPtr, show frameBase cpu + 488#64 = wordAddress (frameBase cpu) 61 from rfl, wordAddress_byte]
    exact digestApart _ (by have := k.isLt; omega)
  have destAt : last.mem.readSize .q (frameBase cpu + 424#64) = dest := digestPtr
  have lanesAt : lanes (frameBase cpu) last = keccakF (beforeFinalPermutation message.bytes) := state
  have ret := digest_return last live sepDigest sepRet (by rw [stack, entryRet]; exact target)
  dsimp only at ret
  obtain ⟨pc, sp, running, success, direction, memory, saved⟩ := ret
  have exitPath : AddressPath base last exitCode := fragment_path entry_exit_fragments.2 startExit running
  have path : AddressPath base cpu (callCode code message.bytes) := by
    unfold callCode
    refine ((entryPath.append loopPath).append ?_).append ?_
    · rw [run_append]; exact lastPath
    · simp only [run_append]; exact exitPath
  simp only [callCode, run_append]
  change let out := runRoundCode exitCode last; _
  refine ⟨success, ?_, ?_, running, direction.trans df, ?_, ?_, ?_, path⟩
  · rw [sp, stack, ← inputSP, BitVec.add_assoc]; rfl
  · rw [pc, stack, entryRet]
  · intro i
    rw [saved i, stack, ← savedBase_at, ← frame_saved_word .entry cpu i]
    change (runRoundCode exitCode last).mem.readSize .q (savedBase cpu + BitVec.ofNat 64 (savedOffset i)) =
      (entered cpu).mem.readSize .q (savedBase cpu + BitVec.ofNat 64 (savedOffset i))
    rw [byteView_read64, memory, stack, destAt, byteView_read64]
    apply read64_eq_of_cells
    intro k
    have position : savedBase cpu + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 k.val =
        frameBase cpu + BitVec.ofNat 64 (440 + savedOffset i + k.val) := by
      rw [savedBase_at, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    have savedFit : savedOffset i < 48 := by
      change 8 * (5 - i.val) < 48
      omega
    have byteFit := k.isLt
    rw [writeWords_outside _ _ _ 4 _ (by rw [position]; exact digestApart _ (by omega))]
    change some (none, last.mem.read _) = some (none, (entered cpu).mem.read _)
    rw [readOutside _ (by
      rw [position, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega)]
  · rw [memory, stack, destAt, reference_eq_squeeze, ← lanesAt,
      ← write_squeezed (byteView last.mem) dest (lanes (frameBase cpu) last)]
    have word := writeWords_congr (byteView last.mem) dest
      (fun i => last.mem.readSize .q (wordAddress (frameBase cpu) i))
      (fun i => (stateLane (lanes (frameBase cpu) last) i).toBitVec) 4 (by
        intro i hi
        simp only [lanes, stateLane_ofLanes _ (by omega : i < 25), readWord, UInt64.toBitVec_ofBitVec])
    rw [word]
  · intro p outside digest
    rw [← byteView_read, memory, stack, destAt]
    unfold Arm64.Memory.read8
    rw [writeWords_outside _ _ _ 4 _ digest]
    exact (readOutside p (by omega)).trans (entered_exterior cpu p outside)

end Crypto.Keccak256.X86_64
