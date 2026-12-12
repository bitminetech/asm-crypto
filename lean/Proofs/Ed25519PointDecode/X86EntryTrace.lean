import Proofs.Ed25519PointDecode.X86Original
import Proofs.Ed25519PointEncode.X86WrapperPaired

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.Ed25519.PointEncode.X86_64 (blockObservation_eq_scalar)
open Crypto.Ed25519.PublicKey.X86_64 (callerEnter_tracePublic)
open Crypto.Ed25519.Freeze.X86_64 (copy shr63 btr63)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.Ed25519.PointAdd.X86_64 (memoryWordsAgrees)
open Crypto.Ed25519.PointEncode.ARM64 (slice_inside)

structure SamePublic {base : Val} (c d : Caller base) : Prop where
  stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp
  inputAddress : c.cpu.regs.get .rdi = d.cpu.regs.get .rdi
  outputAddress : c.cpu.regs.get .rsi = d.cpu.regs.get .rsi
  encoding : inputBytes c.cpu = inputBytes d.cpu
  returnAddress : SavedLink c.cpu = SavedLink d.cpu

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem read_observations {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (ptr : s.regs.get .rdi = t.regs.get .rdi) :
    blockObservation readInput s = blockObservation readInput t := by
  simp (config := {decide := true}) [readInput, copy, loadInput, blockObservation,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step_mov_reg_reg, step_mov_reg_mem, Live, ls, lt, Cpu.getReg, Cpu.setRip,
    Regs.get_set_ne, Ea.addr, Ea.offset, pc, ptr]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem write_observations {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    blockObservation writeOrdinate s = blockObservation writeOrdinate t := by
  simp (config := {decide := true}) [writeOrdinate, storeOrdinate, blockObservation,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step_mov_mem_reg, Live, ls, lt, Cpu.getReg, Cpu.setRip, Cpu.writeMem, Ea.addr, Ea.offset, pc, sp]

private theorem sign_observations {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) :
    blockObservation [copy .rbp .r11, shr63 .rbp] s =
      blockObservation [copy .rbp .r11, shr63 .rbp] t := by
  simp (config := {decide := true}) [copy, shr63, blockObservation,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step_mov_reg_reg, Live, ls, lt, Cpu.setRip, pc]

theorem prepareEvents_paired {base : Val} {c d : Caller base} (same : SamePublic c d) :
    prepareEvents c.cpu = prepareEvents d.cpu := by
  obtain ⟨pa, la, ra, _⟩ := savedFrame_shape c.cpu c.live
  obtain ⟨pb, lb, rb, _⟩ := savedFrame_shape d.cpu d.live
  have initial := c.entry.trans d.entry.symm
  have framePC : (savedFrame c.cpu).rip = (savedFrame d.cpu).rip := by rw [pa, pb, initial]
  have pointer : (savedFrame c.cpu).regs.get .rdi = (savedFrame d.cpu).regs.get .rdi := by
    simp only [ra, rb, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi), same.inputAddress]
  have stackFrame : (savedFrame c.cpu).regs.get .rsp = (savedFrame d.cpu).regs.get .rsp := by
    simp only [ra, rb, Regs.get_set_same, frameArea, Crypto.Poly1305.X86_64.callerStack, same.stack]
  have start := callerEnter_tracePublic 360#64 7 initial same.stack c.live d.live
  obtain ⟨readPCA, readSPA, _, _, _, _, _, _, readLiveA⟩ := readInput_effect (savedFrame c.cpu) la
  obtain ⟨readPCB, readSPB, _, _, _, _, _, _, readLiveB⟩ := readInput_effect (savedFrame d.cpu) lb
  have readPC : (run readInput (savedFrame c.cpu)).rip = (run readInput (savedFrame d.cpu)).rip := by
    rw [readPCA, readPCB, framePC]
  have afterSignA := separateSign_effect (run readInput (savedFrame c.cpu)) readLiveA
  have afterSignB := separateSign_effect (run readInput (savedFrame d.cpu)) readLiveB
  have afterSignPC : (run separateSign (run readInput (savedFrame c.cpu))).rip =
      (run separateSign (run readInput (savedFrame d.cpu))).rip := by rw [afterSignA.1, afterSignB.1, readPC]
  have afterSignSP : (run separateSign (run readInput (savedFrame c.cpu))).regs.get .rsp =
      (run separateSign (run readInput (savedFrame d.cpu))).regs.get .rsp := by
    rw [afterSignA.2.1, afterSignB.2.1, readSPA, readSPB, stackFrame]
  have beforePC (s : Cpu) (l : s.ms = none) :
      (run signPre s).rip = s.rip + 7#64 := by
    have sc : Flags.shiftCount .q 63 ≠ 0 := by decide +kernel
    simp only [signPre, copy, shr63, run, List.foldl_cons, List.foldl_nil, step_mov_reg_reg,
      step_shift_reg_nonzero _ _ _ _ _ sc, Live, l, Cpu.setRip, Cpu.setReg, Cpu.setFlags,
      Cpu.undefBit, BitVec.add_assoc, BitVec.reduceAdd]
  have atClear : (run signPre (run readInput (savedFrame c.cpu))).rip =
      (run signPre (run readInput (savedFrame d.cpu))).rip := by
    rw [beforePC _ readLiveA, beforePC _ readLiveB, readPC]
  dsimp only [prepareEvents]
  have frameObserved : blockObservation saveFrame c.cpu = blockObservation saveFrame d.cpu := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact start
  have stores := write_observations afterSignA.2.2.2.2.2.2.2.2.2 afterSignB.2.2.2.2.2.2.2.2.2 afterSignPC afterSignSP
  change blockObservation writeOrdinate (step (btr63 .r11) (run signPre (run readInput (savedFrame c.cpu)))) =
    blockObservation writeOrdinate (step (btr63 .r11) (run signPre (run readInput (savedFrame d.cpu)))) at stores
  have signObserved : blockObservation signPre (run readInput (savedFrame c.cpu)) =
      blockObservation signPre (run readInput (savedFrame d.cpu)) := sign_observations readLiveA readLiveB readPC
  rw [frameObserved, read_observations la lb framePC pointer, signObserved, atClear, stores]

private theorem savedInput {base : Val} (c : Caller base) : inputBytes (savedFrame c.cpu) = inputBytes c.cpu := by
  have ptr : (savedFrame c.cpu).regs.get .rdi = c.cpu.regs.get .rdi := by
    simp only [(savedFrame_shape c.cpu c.live).2.2.1, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)]
  unfold inputBytes fieldAt
  rw [ptr]
  apply congrArg Words.bytes
  apply memoryWordsAgrees _ _ _ c.inputValid
  intro q inside
  apply savedFrame_frame c.cpu c.live c.frameValid
  intro saved
  rw [savedArea_slice] at saved
  exact c.frameInput q ⟨slice_inside c.frameValid (by decide : 360 + 48 ≤ 408) (by decide) q saved, inside⟩

set_option maxHeartbeats 1800000 in
theorem prepared_inputs_paired {base : Val} {c d : Caller base} (same : SamePublic c d) :
    let s := preparedInput (savedFrame c.cpu)
    let t := preparedInput (savedFrame d.cpu)
    s.regs.get .r9 = t.regs.get .r9 ∧ s.regs.get .r10 = t.regs.get .r10 ∧ s.regs.get .r11 = t.regs.get .r11 := by
  have bytes := (savedInput c).trans (same.encoding.trans (savedInput d).symm)
  have words := RISCV64.words_injective (memoryWords (savedFrame c.cpu) ((savedFrame c.cpu).regs.get .rdi))
    (memoryWords (savedFrame d.cpu) ((savedFrame d.cpu).regs.get .rdi))
    (by rw [← Crypto.X25519.Add.ofLE_words, ← Crypto.X25519.Add.ofLE_words]; exact congrArg EthLib.Base.ByteOrder.ofLE bytes)
  have originalS := (savedFrame_shape c.cpu c.live).2.1
  have originalT := (savedFrame_shape d.cpu d.live).2.1
  obtain ⟨_, _, _, _, lowS, highS, topS, _, liveS⟩ := readInput_effect (savedFrame c.cpu) originalS
  obtain ⟨_, _, _, _, lowT, highT, topT, _, liveT⟩ := readInput_effect (savedFrame d.cpu) originalT
  obtain ⟨_, _, _, _, sepLowS, sepHighS, sepTopS, _, _, signLiveS⟩ := separateSign_effect _ liveS
  obtain ⟨_, _, _, _, sepLowT, sepHighT, sepTopT, _, _, signLiveT⟩ := separateSign_effect _ liveT
  simp only [preparedInput, (writeOrdinate_effect _ signLiveS).2.1, (writeOrdinate_effect _ signLiveT).2.1,
    sepLowS, sepHighS, sepTopS, sepLowT, sepHighT, sepTopT, lowS, lowT, highS, highT, topS, topT]
  exact ⟨congrArg Words.midLow words, congrArg Words.midHigh words, congrArg (Crypto.Ed25519.Freeze.clearTop ∘ Words.high) words⟩

set_option maxRecDepth 14000 in
private theorem rangeObservations {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) :
    blockObservation rangeWords s = blockObservation rangeWords t ∧
    blockObservation rangeTop s = blockObservation rangeTop t ∧
    blockObservation rangeLow s = blockObservation rangeLow t := by
  simp (config := {decide := true}) [rangeWords, rangeTop, rangeLow, blockObservation,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step_mov_reg_reg, step_and_reg_reg, step_inc_reg, step_add_reg_reg, step_cmp_reg_imm,
    Live, ls, lt, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, pc]

theorem rangeEvents_paired {base : Val} {c d : Caller base} (same : SamePublic c d) :
    rangeEvents (preparedInput (savedFrame c.cpu)) = rangeEvents (preparedInput (savedFrame d.cpu)) := by
  let s := preparedInput (savedFrame c.cpu)
  let t := preparedInput (savedFrame d.cpu)
  have liveS : s.ms = none := preparedLive c
  have liveT : t.ms = none := preparedLive d
  have pcS : s.rip = base + 66#64 := preparedPC c
  have pcT : t.rip = base + 66#64 := preparedPC d
  have pc := pcS.trans pcT.symm
  have passS : canonical (s.rip + 30#64) = true := by
    rw [pcS, BitVec.add_assoc]
    exact c.canonicalDecoder 96 (by decide +kernel)
  have passT : canonical (t.rip + 30#64) = true := by rwa [← pc]
  obtain ⟨a, b, high⟩ := prepared_inputs_paired same
  obtain ⟨wordsPC1, _, high1, _, wordsLive1, _⟩ := rangeWords_effect s liveS passS
  obtain ⟨wordsPC2, _, high2, _, wordsLive2, _⟩ := rangeWords_effect t liveT passT
  have middlePC : (run rangeWords s).rip = (run rangeWords t).rip := by
    rw [wordsPC1, wordsPC2, a, b, pc]
  have wordsTest : ((run rangeWords s).rip = s.rip + 11#64) ↔
      ((run rangeWords t).rip = t.rip + 11#64) := by rw [middlePC, pc]
  have observations := (rangeObservations liveS liveT pc).1
  change rangeEvents s = rangeEvents t
  dsimp only [rangeEvents]
  rw [observations]
  by_cases words : (run rangeWords s).rip = s.rip + 11#64
  · rw [if_pos words, if_pos (wordsTest.mp words)]
    have followS : canonical ((run rangeWords s).rip + 19#64) = true := by
      rw [words, BitVec.add_assoc]
      exact passS
    have followT : canonical ((run rangeWords t).rip + 19#64) = true := by rwa [← middlePC]
    obtain ⟨endPC1, _, _, endLive1, _⟩ := rangeTop_effect _ wordsLive1 followS
    obtain ⟨endPC2, _, _, endLive2, _⟩ := rangeTop_effect _ wordsLive2 followT
    have endPC : (run rangeTop (run rangeWords s)).rip = (run rangeTop (run rangeWords t)).rip := by
      rw [endPC1, endPC2, middlePC, high1, high2, high]
    have topTest : ((run rangeTop (run rangeWords s)).rip = s.rip + 20#64) ↔
        ((run rangeTop (run rangeWords t)).rip = t.rip + 20#64) := by rw [endPC, pc]
    rw [(rangeObservations wordsLive1 wordsLive2 middlePC).2.1]
    by_cases top : (run rangeTop (run rangeWords s)).rip = s.rip + 20#64
    · rw [if_pos top, if_pos (topTest.mp top), (rangeObservations endLive1 endLive2 endPC).2.2]
    · rw [if_neg top, if_neg (fun h => top (topTest.mpr h))]
  · rw [if_neg words, if_neg (fun h => words (wordsTest.mpr h))]

theorem Ready.paired {base : Val} {c d : Caller base} {a b : List Event}
    (one : Ready c a) (other : Ready d b) (same : SamePublic c d) : a = b := by
  rw [one.trace, other.trace, prepareEvents_paired same, rangeEvents_paired same]

end Crypto.Ed25519.PointDecode.X86_64
