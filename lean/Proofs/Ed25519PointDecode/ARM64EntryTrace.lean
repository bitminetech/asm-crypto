import Proofs.Ed25519PointDecode.ARM64ControlTrace

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.Poly1305.ARM64 (callerEnter)
open Crypto.HMACSHA256.ARM64 (frameEnterEvents)
open Crypto.X25519.Add (Words)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

def rangeRegisters (s : State) : Words :=
  ⟨s.readReg64 .x9, s.readReg64 .x10, s.readReg64 .x11, s.readReg64 .x12⟩

structure RangePublic (s t : State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  words : rangeRegisters s = rangeRegisters t

theorem RangeReplay.paired {base : BitVec 64} {s t : FramedCPU} {a b : List InstructionObservation}
    (first : RangeReplay base s a) (second : RangeReplay base t b) (pub : RangePublic s.cpu t.cpu) :
    a = b := by
  have aWord := words_effect s.cpu
  have bWord := words_effect t.cpu
  have aTop := top_effect (rangeWordState s).cpu
  have bTop := top_effect (rangeWordState t).cpu
  have low : s.cpu.readReg64 .x9 = t.cpu.readReg64 .x9 := congrArg Words.low pub.words
  have midLow : s.cpu.readReg64 .x10 = t.cpu.readReg64 .x10 := congrArg Words.midLow pub.words
  have midHigh : s.cpu.readReg64 .x11 = t.cpu.readReg64 .x11 := congrArg Words.midHigh pub.words
  have high : s.cpu.readReg64 .x12 = t.cpu.readReg64 .x12 := congrArg Words.high pub.words
  have wordPC : (rangeWordState s).cpu.pc = (rangeWordState t).cpu.pc := by
    rw [show (rangeWordState s).cpu.pc = _ from aWord.1, show (rangeWordState t).cpu.pc = _ from bWord.1]
    rw [pub.pc, midLow, midHigh]
  have wordSP : (rangeWordState s).cpu.sp = (rangeWordState t).cpu.sp :=
    aWord.2.2.1.trans (pub.sp.trans bWord.2.2.1.symm)
  have topPC : (rangeTopState s).cpu.pc = (rangeTopState t).cpu.pc := by
    rw [show (rangeTopState s).cpu.pc = _ from aTop.1, show (rangeTopState t).cpu.pc = _ from bTop.1]
    rw [show (rangeWordState s).cpu.readReg64 .x12 = s.cpu.readReg64 .x12 from aWord.2.2.2.2.2,
      show (rangeWordState t).cpu.readReg64 .x12 = t.cpu.readReg64 .x12 from bWord.2.2.2.2.2, wordPC, high]
  have topSP : (rangeTopState s).cpu.sp = (rangeTopState t).cpu.sp :=
    aTop.2.2.1.trans (wordSP.trans bTop.2.2.1.symm)
  have aLow := low_effect (rangeTopState s).cpu
  have bLow := low_effect (rangeTopState t).cpu
  have lowPC : (rangeLowState s).cpu.pc = (rangeLowState t).cpu.pc := by
    rw [show (rangeLowState s).cpu.pc = _ from aLow.1, show (rangeLowState t).cpu.pc = _ from bLow.1]
    rw [show (rangeTopState s).cpu.readReg64 .x9 = s.cpu.readReg64 .x9 from aTop.2.2.2.2.trans aWord.2.2.2.2.1,
      show (rangeTopState t).cpu.readReg64 .x9 = t.cpu.readReg64 .x9 from bTop.2.2.2.2.trans bWord.2.2.2.2.1, topPC, low]
  have lowSP : (rangeLowState s).cpu.sp = (rangeLowState t).cpu.sp :=
    aLow.2.2.1.trans (topSP.trans bLow.2.2.1.symm)
  have wordObs {a b : List InstructionObservation}
      (x : FramedReplay (program base) s rangeWords a (rangeWordState s))
      (y : FramedReplay (program base) t rangeWords b (rangeWordState t)) : a = b :=
    x.publicBranch (known := []) (code := rangeWords.take 2) (op := .bCond .NE 24#64) y
      ⟨pub.pc, pub.sp, fun _ h => nomatch h⟩ rfl (by decide +kernel) wordPC wordSP (fun _ => rfl)
  have topObs {a b : List InstructionObservation}
      (x : FramedReplay (program base) (rangeWordState s) rangeTop a (rangeTopState s))
      (y : FramedReplay (program base) (rangeWordState t) rangeTop b (rangeTopState t)) : a = b :=
    x.publicBranch (known := []) (code := rangeTop.take 2) (op := .bCond .NE 12#64) y
      ⟨wordPC, wordSP, fun _ h => nomatch h⟩ rfl (by decide +kernel) topPC topSP (fun _ => rfl)
  have lowObs {a b : List InstructionObservation}
      (x : FramedReplay (program base) (rangeTopState s) rangeLow a (rangeLowState s))
      (y : FramedReplay (program base) (rangeTopState t) rangeLow b (rangeLowState t)) : a = b :=
    x.publicBranch (known := []) (code := rangeLow.take 1) (op := .bCond .CS 624#64) y
      ⟨topPC, topSP, fun _ h => nomatch h⟩ rfl (by decide +kernel) lowPC lowSP (fun _ => rfl)
  have wordsSame : (rangeWordState s).cpu.pc = s.cpu.pc + 12#64 ↔
      (rangeWordState t).cpu.pc = t.cpu.pc + 12#64 := by rw [wordPC, pub.pc]
  have topSame : (rangeTopState s).cpu.pc = s.cpu.pc + 24#64 ↔
      (rangeTopState t).cpu.pc = t.cpu.pc + 24#64 := by rw [topPC, pub.pc]
  cases first with
  | words a done =>
    cases second with
    | words b _ => exact wordObs a b
    | top _ p _ _ | low _ p _ _ _ => exact False.elim (done (wordsSame.mpr p))
  | top a more b done =>
    cases second with
    | words _ stop => exact False.elim (stop (wordsSame.mp more))
    | top a' _ b' _ => exact congrArg₂ List.append (wordObs a a') (topObs b b')
    | low _ _ _ p _ => exact False.elim (done (topSame.mpr p))
  | low a more b last c =>
    cases second with
    | words _ stop => exact False.elim (stop (wordsSame.mp more))
    | top _ _ _ stop => exact False.elim (stop (topSame.mp last))
    | low a' _ b' _ c' => rw [wordObs a a', topObs b b', lowObs c c']

structure EntryTrace (base : BitVec 64) (s : FramedCPU) (events : List InstructionObservation) : Prop where
  parts : ∃ a b c,
    FramedReplay (program base) s (callerEnter 352#12) a ⟨savedFrame s.cpu, s.fpcr⟩ ∧
    FramedReplay (program base) ⟨savedFrame s.cpu, s.fpcr⟩ (readInput ++ writeOrdinate) b
      ⟨preparedInput (savedFrame s.cpu), s.fpcr⟩ ∧
    RangeReplay base ⟨preparedInput (savedFrame s.cpu), s.fpcr⟩ c ∧ events = a ++ b ++ c

theorem EntryTrace.paired {base : BitVec 64} {s t : FramedCPU} {a b : List InstructionObservation}
    (first : EntryTrace base s a) (second : EntryTrace base t b)
    (g : RangeInvocation s.cpu) (h : RangeInvocation t.cpu) (pc : s.cpu.pc = t.cpu.pc)
    (sp : s.cpu.sp = t.cpu.sp) (input : s.cpu.readReg64 .x0 = t.cpu.readReg64 .x0)
    (guard : RangePublic (preparedInput (savedFrame s.cpu)) (preparedInput (savedFrame t.cpu))) : a = b := by
  obtain ⟨a1, a2, a3, enter, read, range, all⟩ := first.parts
  obtain ⟨b1, b2, b3, enter', read', range', all'⟩ := second.parts
  rw [all, all', enter.toReplay.decoded_events, enter'.toReplay.decoded_events,
    entry_observations s.cpu g.aligned g.frameAligned g.saveWrite,
    entry_observations t.cpu h.aligned h.frameAligned h.saveWrite, pc, sp]
  have x := savedFrame_shape s.cpu g
  have y := savedFrame_shape t.cpu h
  have same : PublicRegisters [0] (savedFrame s.cpu) (savedFrame t.cpu) := by
    refine ⟨x.1.trans ((congrArg (· + 32#64) pc).trans y.1.symm), ?_, ?_⟩
    · rw [x.2.1, y.2.1, frameArea, frameArea, sp]
    · intro r rIn
      have atInput : r = 0#5 := by simpa using rIn
      subst r
      exact x.2.2.2.1.trans (input.trans y.2.2.2.1.symm)
  rw [read.publicStraight read' same rfl (by decide +kernel), range.paired range' guard]

end Crypto.Ed25519.PointDecode.ARM64
