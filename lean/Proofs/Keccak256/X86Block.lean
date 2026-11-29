import Proofs.Keccak256.X86Absorb
import Proofs.Keccak256.X86Output
import Proofs.Keccak256.LaneBytes

namespace Crypto.Keccak256.X86_64

open X86
open EthLib.Cryptography.Hash.Keccak
open Crypto.X86_64 (byteView byteView_read byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (write64_cells_outside)

def blockCode (roundBody : List Instr) : List Instr :=
  [absorbSetup] ++ absorbPrefix 17 ++ preparePermutation ++ permutationCode roundBody 24 ++ afterBlock

structure BlockEntry (base : Val) (cpu : Cpu) (block : Nat → UInt64) : Prop where
  pc : cpu.rip = base + 189#64
  live : cpu.ms = none
  absorbTarget : canonical (base + 0xbf#64) = true
  roundTarget : canonical (base + 0xf5#64) = true
  loopTarget : canonical (base + 77#64) = true
  source : ∀ i < 17, cpu.mem.readSize .q (wordAddress (cpu.regs.get .rsi) i) = (block i).toBitVec
  separated : ∀ i < 17, ∀ k : Fin 8,
    136 ≤ (wordAddress (cpu.regs.get .rsi) i + BitVec.ofNat 64 k.val - cpu.regs.get .rsp).toNat
  table : ∀ i : Fin ROUNDS, cpu.mem.readSize .q (wordAddress (base + 0x700#64) i.val) = RC[i].toBitVec
  tableSeparated : ∀ i : Fin ROUNDS, ∀ k : Fin 8,
    416 ≤ (wordAddress (base + 0x700#64) i.val + BitVec.ofNat 64 k.val - cpu.regs.get .rsp).toNat

private theorem run_append (a b : List Instr) (cpu : Cpu) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

private theorem one_step (i : Instr) (cpu : Cpu) : runRoundCode [i] cpu = X86.step i cpu := rfl

theorem afterRegion {frame p : Val} (outside : OutsideFrameWords frame p) :
    400 ≤ (p - frame).toNat := by
  by_contra! within
  let offset := (p - frame).toNat
  let slot := offset / 8
  let byte : Fin 8 := ⟨offset % 8, Nat.mod_lt _ (by decide)⟩
  have atSlot : p = wordAddress frame slot + BitVec.ofNat 64 byte.val := by
    rw [wordAddress_byte, show 8 * slot + byte.val = offset by dsimp [slot, byte]; omega]
    exact (Crypto.ARM64.Imported.address_reconstruct _ _).symm
  exact outside slot (by change offset / 8 < 50; have : offset < 400 := within; omega) byte atSlot

theorem outsideFrame_of_distance {frame p : Val} (outside : 400 ≤ (p - frame).toNat) :
    OutsideFrameWords frame p := by
  intro word bound byte equal
  rw [equal, wordAddress_distance _ (by omega) byte] at outside
  have := byte.isLt
  omega

private theorem same_word {frame : Val} {before after : Mem} {word : Nat}
    (cells : ∀ k : Fin 8, after.read (wordAddress frame word + BitVec.ofNat 64 k.val) =
      before.read (wordAddress frame word + BitVec.ofNat 64 k.val)) :
    after.readSize .q (wordAddress frame word) = before.readSize .q (wordAddress frame word) := by
  rw [byteView_read64, byteView_read64]
  exact read64_eq_of_cells _ (fun k => by
    change some (none, after.read _) = some (none, before.read _)
    rw [cells k])

set_option maxRecDepth 8192 in
theorem prepared_memory (cpu : Cpu) :
    let frame := cpu.regs.get .rsp
    let old := byteView cpu.mem
    byteView (preparedMem cpu) =
      (old.write64 (wordAddress frame 50) (cpu.regs.get .rsi + 136#64)).write64
        (wordAddress frame 51) (cpu.mem.readSize .q (wordAddress frame 51) - 136#64) := by
  have readBack := readWord_write_outside (byteView cpu.mem) (wordAddress (cpu.regs.get .rsp) 51)
    (wordAddress (cpu.regs.get .rsp) 50) (cpu.regs.get .rsi + 136#64)
    (wordAddress_ne_of_bounds (by decide : 51 < 2^61) (by decide : 50 < 2^61) (by decide))
  simp only [preparedMem, byteView_write64, byteView_read64]
  exact congrArg (fun value => ((byteView cpu.mem).write64 (wordAddress (cpu.regs.get .rsp) 50)
    (cpu.regs.get .rsi + 136#64)).write64 (wordAddress (cpu.regs.get .rsp) 51) (value - 136#64)) readBack

structure BlockExit (base : Val) (cpu out : Cpu) (block : Nat → UInt64) : Prop where
  pc : out.rip = base + (if cpu.mem.readSize .q (cpu.regs.get .rsp + 416#64) = 0#64 then 77 else 1727)
  stack : out.regs.get .rsp = cpu.regs.get .rsp
  live : out.ms = none
  df : out.flags.df = cpu.flags.df
  data : out.mem.readSize .q (cpu.regs.get .rsp + 400#64) = cpu.regs.get .rsi + 136#64
  count : out.mem.readSize .q (cpu.regs.get .rsp + 408#64) =
    cpu.mem.readSize .q (cpu.regs.get .rsp + 408#64) - 136#64
  last : out.mem.readSize .q (cpu.regs.get .rsp + 416#64) = cpu.mem.readSize .q (cpu.regs.get .rsp + 416#64)
  state : lanes (cpu.regs.get .rsp) out =
    keccakF (Internal.absorbBlock RATE_256 (lanes (cpu.regs.get .rsp) cpu) (fun off => block (off / 8)) 0)
  outside : ∀ p, 416 ≤ (p - cpu.regs.get .rsp).toNat → out.mem.read p = cpu.mem.read p

def absorbStart (cpu : Cpu) : Cpu := X86.step absorbSetup cpu

def afterAbsorb (cpu : Cpu) : Cpu := runRoundCode (absorbPrefix 17) (absorbStart cpu)

def permutationStart (cpu : Cpu) : Cpu := runRoundCode preparePermutation (afterAbsorb cpu)

structure BlockStages (base : Val) (cpu : Cpu) : Prop where
  absorbPC : (absorbStart cpu).rip = base + 0xbf#64
  absorbCount : (absorbStart cpu).regs.get .rcx = 0#64
  absorbStack : (absorbStart cpu).regs.get .rsp = cpu.regs.get .rsp
  absorbSource : (absorbStart cpu).regs.get .rsi = cpu.regs.get .rsi
  absorbLive : (absorbStart cpu).ms = none
  absorbedStack : (afterAbsorb cpu).regs.get .rsp = cpu.regs.get .rsp
  ready : PermutationEntry base (cpu.regs.get .rsp) (base + 0x700#64) (permutationStart cpu) 0 24


set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem block_fragments :
    checkFragment 189 [absorbSetup] = true ∧ checkFragment 206 preparePermutation = true ∧
      checkFragment 1712 afterBlock = true := by decide +kernel

attribute [local irreducible] runRoundCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem run_block {base : Val} {code : List Instr} (identified : roundCode = some code)
    (cpu : Cpu) (block : Nat → UInt64) (entry : BlockEntry base cpu block) :
    BlockExit base cpu (runRoundCode (blockCode code) cpu) block ∧
      AddressPath base cpu (blockCode code) ∧ BlockStages base cpu := by
  let frame := cpu.regs.get .rsp
  let initial := X86.step absorbSetup cpu
  have step := zero_r32 cpu .rcx entry.live
  have initPc : initial.rip = base + 0xbf#64 := by
    change (X86.step absorbSetup cpu).rip = _
    rw [absorbSetup, step]
    change cpu.rip + 2#64 = _
    rw [entry.pc, BitVec.add_assoc]
    rfl
  have initCount : initial.regs.get .rcx = 0#64 := by
    change (X86.step absorbSetup cpu).regs.get .rcx = _
    rw [absorbSetup, step]
    simp
  have initStack : initial.regs.get .rsp = frame := by
    change (X86.step absorbSetup cpu).regs.get .rsp = _
    rw [absorbSetup, step]
    simp (config := { decide := true }) [Regs.get_set_ne, frame]
  have initSource : initial.regs.get .rsi = cpu.regs.get .rsi := by
    change (X86.step absorbSetup cpu).regs.get .rsi = _
    rw [absorbSetup, step]
    simp (config := { decide := true }) [Regs.get_set_ne]
  have initLive : initial.ms = none := by
    change (X86.step absorbSetup cpu).ms = _
    rw [absorbSetup, step]
    exact entry.live
  have initDf : initial.flags.df = cpu.flags.df := by
    change (X86.step absorbSetup cpu).flags.df = _
    rw [absorbSetup, step]
    rfl
  have initMem : initial.mem = cpu.mem := by
    change (X86.step absorbSetup cpu).mem = _
    rw [absorbSetup, step]
    rfl
  have separate : ∀ i < 17, ∀ k : Fin 8,
      136 ≤ (wordAddress (initial.regs.get .rsi) i + BitVec.ofNat 64 k.val - initial.regs.get .rsp).toNat := by
    rw [initStack, initSource]
    exact entry.separated
  let mixed := runRoundCode (absorbPrefix 17) initial
  have absorbed : Absorbed base initial mixed 17 :=
    absorb_prefix base initial initPc initCount initLive entry.absorbTarget separate 17 (by decide)
  let prepared := runRoundCode preparePermutation mixed
  obtain ⟨prepPc, prepStack, prepTable, prepCount, prepLive, prepDf, prepMem⟩ := prepare_effect mixed absorbed.live
  have mixStack : mixed.regs.get .rsp = frame := absorbed.stack.trans initStack
  have mixSource : mixed.regs.get .rsi = cpu.regs.get .rsi := absorbed.source.trans initSource
  have mixPc : mixed.rip = base + 0xce#64 := absorbed.pc
  have prepOutside (p : Val) (outside : 416 ≤ (p - frame).toNat) :
      prepared.mem.read p = cpu.mem.read p := by
    rw [← byteView_read, ← byteView_read, prepMem, prepared_memory, mixStack]
    apply Crypto.ARM64.Imported.read8_of_cell
    rw [write64_cells_outside _ _ _ _ (outside_word_of_distance (by decide : 51 < 2^61) outside),
      write64_cells_outside _ _ _ _ (outside_word_of_distance (by decide : 50 < 2^61) (by omega))]
    exact (absorbed.outside p (by rw [initStack]; omega)).trans (congrArg (fun m => (byteView m).cells p) initMem)
  have tableAt : prepared.regs.get .rsi = wordAddress (base + 0x700#64) 0 := by
    change (runRoundCode preparePermutation mixed).regs.get .rsi = _
    rw [prepTable, mixPc, BitVec.add_assoc, wordAddress,
      show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
    rfl
  have constant (i : Fin ROUNDS) : prepared.mem.readSize .q (wordAddress (base + 0x700#64) i.val) = RC[i].toBitVec := by
    rw [← entry.table i]
    exact same_word fun k => prepOutside _ (entry.tableSeparated i k)
  let permutation := runRoundCode (permutationCode code 24) prepared
  have ready : PermutationEntry base frame (base + 0x700#64) prepared 0 24 := by
    have on : prepared.stopped = false := by
      change (runRoundCode preparePermutation mixed).ms.isSome = false
      rw [prepLive]
      rfl
    refine ⟨?_, on, prepStack.trans mixStack, tableAt, prepCount, constant,
      fun i k => outsideFrame_of_distance (Nat.le_trans (by decide) (entry.tableSeparated i k))⟩
    rw [prepPc, mixPc, BitVec.add_assoc]
    rfl
  obtain ⟨fast, roundEnd, permDf, preserved, roundPath⟩ := run_permutation identified entry.roundTarget 24 0 prepared (by decide) ready
  have live : permutation.ms = none := by simpa [Cpu.stopped] using roundEnd.running
  have untouched (p : Val) (outside : 416 ≤ (p - frame).toNat) : permutation.mem.read p = cpu.mem.read p :=
    (preserved p (outsideFrame_of_distance (Nat.le_trans (by decide) outside))).trans (prepOutside p outside)
  have beyond (i j : Nat) (iBound : i < 2^61) (jBound : j < 2^61) (different : i ≠ j) :
      ∀ k l : Fin 8, wordAddress frame i + BitVec.ofNat 64 k.val ≠ wordAddress frame j + BitVec.ofNat 64 l.val :=
    wordAddress_ne_of_bounds iBound jBound different
  have unchangedWord (word : Nat) (range : 50 ≤ word) (fit : word < 2^61) :
      permutation.mem.readSize .q (wordAddress frame word) = prepared.mem.readSize .q (wordAddress frame word) :=
    same_word fun k => preserved _ (outsideFrame_of_distance (by rw [wordAddress_distance _ fit]; omega))
  have mixedLength : mixed.mem.readSize .q (wordAddress frame 51) = cpu.mem.readSize .q (wordAddress frame 51) := by
    apply same_word
    intro k
    rw [← byteView_read, ← byteView_read, ← initMem]
    have keep := absorbed.outside (wordAddress frame 51 + BitVec.ofNat 64 k.val)
      (by rw [initStack, wordAddress_distance _ (by decide)]; omega)
    exact Crypto.ARM64.Imported.read8_of_cell _ keep
  have writeBack := prepared_memory mixed
  dsimp only at writeBack
  rw [mixStack] at writeBack
  have pointerResult : permutation.mem.readSize .q (wordAddress frame 50) = cpu.regs.get .rsi + 136#64 := by
    rw [unchangedWord 50 (by decide) (by decide), byteView_read64, prepMem, writeBack]
    rw [readWord_write_outside _ _ _ _ (beyond 50 51 (by decide) (by decide) (by decide)),
      readWord_write_same, mixSource]
  have lengthResult : permutation.mem.readSize .q (wordAddress frame 51) =
      cpu.mem.readSize .q (wordAddress frame 51) - 136#64 := by
    rw [unchangedWord 51 (by decide) (by decide), byteView_read64, prepMem, writeBack, readWord_write_same, mixedLength]
  have lanesPrepared : lanes frame prepared = lanes frame mixed := by
    apply stateLane_ext
    intro i within
    simp only [lanes, stateLane_ofLanes _ within, readWord]
    apply congrArg UInt64.ofBitVec
    rw [byteView_read64, byteView_read64, prepMem, writeBack]
    rw [readWord_write_outside _ _ _ _ (beyond i 51 (by omega) (by decide) (by omega)),
      readWord_write_outside _ _ _ _ (beyond i 50 (by omega) (by decide) (by omega))]
  have flagOnFrame : permutation.mem.readSize .q (frame + 416#64) =
      cpu.mem.readSize .q (frame + 416#64) :=
    same_word (word := 52) fun k => untouched _ (by rw [wordAddress_distance _ (by decide)]; omega)
  have flag : permutation.mem.readSize .q (permutation.regs.get .rsp + 416#64) =
      cpu.mem.readSize .q (frame + 416#64) := by
    rw [roundEnd.stack]
    exact flagOnFrame
  have endStep := afterBlock_effect base permutation live roundEnd.pc entry.loopTarget
  dsimp only at endStep
  have path : AddressPath base cpu (blockCode code) := by
    have head : AddressPath base cpu [absorbSetup] := fragment_path block_fragments.1 entry.pc
      (by rw [one_step]; exact initLive)
    have prepPath : AddressPath base mixed preparePermutation := fragment_path block_fragments.2.1 mixPc prepLive
    have branchPath : AddressPath base permutation afterBlock := fragment_path block_fragments.2.2 roundEnd.pc (by
      rw [endStep]; exact live)
    unfold blockCode
    refine (((head.append ?_).append ?_).append ?_).append ?_
    · rw [one_step]; exact absorbed.path
    · simp only [run_append, one_step]; exact prepPath
    · simp only [run_append, one_step]; exact roundPath
    · simp only [run_append, one_step]; exact branchPath
  refine ⟨?_, path, ⟨initPc, initCount, initStack, initSource, initLive, mixStack, ready⟩⟩
  simp only [blockCode, run_append, one_step]
  change BlockExit base cpu (runRoundCode afterBlock permutation) block
  rw [endStep, flag]
  refine ⟨rfl, roundEnd.stack, live, ?_, pointerResult, lengthResult, flagOnFrame, ?_, untouched⟩
  · change permutation.flags.df = cpu.flags.df
    exact permDf.trans (prepDf.trans (absorbed.direction.trans initDf))
  · change lanes frame permutation = _
    rw [fast, roundLoop_eq, lanesPrepared]
    have encoded (i : Nat) (atInput : i < 17) :
        initial.mem.readSize .q (wordAddress (initial.regs.get .rsi) i) = (block i).toBitVec := by
      rw [initMem, initSource]
      exact entry.source i atInput
    have mixedLanes := absorb_state base initial mixed absorbed block encoded
    rw [initStack] at mixedLanes
    rw [mixedLanes]
    have prior : lanes frame initial = lanes frame cpu := by
      unfold lanes
      congr 1
      funext i
      simp only [readWord, initMem]
    rw [prior]

end Crypto.Keccak256.X86_64
