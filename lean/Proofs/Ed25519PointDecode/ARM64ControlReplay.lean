import Proofs.Ed25519PointDecode.ARM64Control
import Proofs.Ed25519PointDecode.ARM64ControlStores
import Proofs.Ed25519PointDecode.ARM64FieldFrames

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted decodeAt fragment_replay Replay run_append)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation)

private theorem controlSegmentReplay {base : BitVec 64} {s : State} {front : List Instr} {op : Instr}
    {entry branch : Nat} (checked : checkStraightLine program entry front = true)
    (encoded : decodeAt program branch = some op) (fits : branch < 2 ^ 64)
    (loaded : (program base).CodeLoaded s.mem) (pc : s.pc = base + BitVec.ofNat 64 entry)
    (atBranch : (runDecoded front s).pc = base + BitVec.ofNat 64 branch)
    (liveAtBranch : (runDecoded front s).status = .Running)
    (done : (runDecoded (front ++ [op]) s).status = .Running) :
    ∃ events, Replay (program base) s (front ++ [op]) events (runDecoded (front ++ [op]) s) := by
  let r := runDecoded front s
  obtain ⟨events, ran⟩ := fragment_replay checked pc loaded liveAtBranch
  have delta : (r.pc - base).toNat = branch := by
    change (r.pc - base).toNat = _
    rw [show r.pc = base + BitVec.ofNat 64 branch from atBranch,
      Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have declared : (program base).fetch r.pc = some op := by
    change ((program base).readWordOff (r.pc - base).toNat).bind Arm64.decode = _
    rw [delta]
    exact encoded
  have fetched := Crypto.ARM64.Imported.loaded_fetch_of_fetch
    (ran.keeps_code (checkStraightLine_permitted checked) loaded) declared
  have shape : runDecoded (front ++ [op]) s = execute op r := by rw [run_append]; rfl
  rw [shape] at done ⊢
  have last : Replay (program base) r [op] [instructionObservation op r] (execute op r) :=
    .step liveAtBranch declared fetched (.nil _ done)
  exact ⟨_, ran.append last⟩

set_option maxRecDepth 16000 in
private theorem branchCertificates :
    checkStraightLine program 408 (firstCheck.take 12) = true ∧
      decodeAt program 456 = some (.bCond .EQ 76#64) ∧
    checkStraightLine program 460 (secondCheck.take 12) = true ∧
      decodeAt program 508 = some (.bCond .NE 204#64) ∧
    checkStraightLine program 544 (nonzeroCheck.take 6) = true ∧
      decodeAt program 568 = some (.bCond .NE 8#64) ∧
    checkStraightLine program 576 (parityCheck.take 3) = true ∧
      decodeAt program 588 = some (.bCond .EQ 32#64) := by decide +kernel

theorem firstCheck_framed (base : BitVec 64) (s : FramedCPU)
    (pc : s.cpu.pc = base + 408#64) (live : s.cpu.status = .Running)
    (loaded : (program base).CodeLoaded s.cpu.mem) (aligned : s.cpu.spAligned = true)
    (left : fieldReadable s.cpu 224) (right : fieldReadable s.cpu 128) :
    ∃ events, FramedReplay (program base) s firstCheck events
      ⟨runDecoded firstCheck s.cpu, s.fpcr⟩ := by
  have beforeBranch := compareFields_prefix s.cpu 128 .EQ 76#64 aligned left right
  have endState := firstCheck_effect s.cpu aligned left right
  have branchPC : (runDecoded (firstCheck.take 12) s.cpu).pc = base + 456#64 := by
    rw [show (runDecoded (firstCheck.take 12) s.cpu).pc = s.cpu.pc + 48#64 from beforeBranch.1, pc]
    bv_omega
  obtain ⟨events, ran⟩ := controlSegmentReplay branchCertificates.1 branchCertificates.2.1
    (by decide) loaded pc branchPC (beforeBranch.2.2.2.1.trans live) (endState.2.2.2.1.trans live)
  exact ⟨events, framedReplay ran (decoderAllScalar base) s.fpcr⟩

theorem secondCheck_framed (base : BitVec 64) (s : FramedCPU)
    (pc : s.cpu.pc = base + 460#64) (live : s.cpu.status = .Running)
    (loaded : (program base).CodeLoaded s.cpu.mem) (aligned : s.cpu.spAligned = true)
    (left : fieldReadable s.cpu 224) (right : fieldReadable s.cpu 192) :
    ∃ events, FramedReplay (program base) s secondCheck events
      ⟨runDecoded secondCheck s.cpu, s.fpcr⟩ := by
  have beforeBranch := compareFields_prefix s.cpu 192 .NE 204#64 aligned left right
  have endState := secondCheck_effect s.cpu aligned left right
  have branchPC : (runDecoded (secondCheck.take 12) s.cpu).pc = base + 508#64 := by
    rw [show (runDecoded (secondCheck.take 12) s.cpu).pc = s.cpu.pc + 48#64 from beforeBranch.1, pc]
    bv_omega
  obtain ⟨events, ran⟩ := controlSegmentReplay branchCertificates.2.2.1 branchCertificates.2.2.2.1
    (by decide) loaded pc branchPC (beforeBranch.2.2.2.1.trans live) (endState.2.2.2.1.trans live)
  exact ⟨events, framedReplay ran (decoderAllScalar base) s.fpcr⟩

theorem nonzeroCheck_framed (base : BitVec 64) (s : FramedCPU)
    (pc : s.cpu.pc = base + 544#64) (live : s.cpu.status = .Running)
    (loaded : (program base).CodeLoaded s.cpu.mem) (aligned : s.cpu.spAligned = true)
    (readable : fieldReadable s.cpu 96) :
    ∃ events, FramedReplay (program base) s nonzeroCheck events
      ⟨runDecoded nonzeroCheck s.cpu, s.fpcr⟩ := by
  have beforeBranch := nonzeroCheck_prefix s.cpu aligned readable
  have endState := nonzeroCheck_effect s.cpu aligned readable
  have branchPC : (runDecoded (nonzeroCheck.take 6) s.cpu).pc = base + 568#64 := by
    rw [beforeBranch.1, pc]
    bv_omega
  obtain ⟨events, ran⟩ := controlSegmentReplay branchCertificates.2.2.2.2.1 branchCertificates.2.2.2.2.2.1
    (by decide) loaded pc branchPC (beforeBranch.2.2.2.1.trans live) (endState.2.2.2.1.trans live)
  exact ⟨events, framedReplay ran (decoderAllScalar base) s.fpcr⟩

theorem parityCheck_framed (base : BitVec 64) (s : FramedCPU)
    (pc : s.cpu.pc = base + 576#64) (live : s.cpu.status = .Running)
    (loaded : (program base).CodeLoaded s.cpu.mem) (aligned : s.cpu.spAligned = true)
    (readable : s.cpu.mem.canRead (s.cpu.sp + 96#64) 8 = true) :
    ∃ events, FramedReplay (program base) s parityCheck events
      ⟨runDecoded parityCheck s.cpu, s.fpcr⟩ := by
  have beforeBranch := parityCheck_prefix s.cpu aligned readable
  have endState := parityCheck_effect s.cpu aligned readable
  have branchPC : (runDecoded (parityCheck.take 3) s.cpu).pc = base + 588#64 := by
    rw [beforeBranch.1, pc]
    bv_omega
  obtain ⟨events, ran⟩ := controlSegmentReplay branchCertificates.2.2.2.2.2.2.1 branchCertificates.2.2.2.2.2.2.2
    (by decide) loaded pc branchPC (beforeBranch.2.2.2.1.trans live) (endState.2.2.2.1.trans live)
  exact ⟨events, framedReplay ran (decoderAllScalar base) s.fpcr⟩


set_option maxRecDepth 16000 in
private theorem controlStraightLine :
    checkStraightLine program 92 initializeConstants = true ∧
    checkStraightLine program 404 [selectRoot 32] = true ∧
    checkStraightLine program 528 [selectRoot 160] = true ∧
    checkStraightLine program 620 outputCoordinates = true ∧
    checkStraightLine program 704 (success.take 1) = true ∧
    decodeAt program 708 = some (.b 8#64) ∧
    decodeAt program 572 = some negativeZero := by decide +kernel

theorem initializeConstants_framed (base : BitVec 64) (s : FramedCPU)
    (pc : s.cpu.pc = base + 92#64) (live : s.cpu.status = .Running)
    (loaded : (program base).CodeLoaded s.cpu.mem)
    (zeroWrite : fieldWritable s.cpu.mem (s.cpu.sp + 288#64))
    (oneWrite : fieldWritable s.cpu.mem (s.cpu.sp + 320#64)) :
    ∃ events, FramedReplay (program base) s initializeConstants events
      ⟨runDecoded initializeConstants s.cpu, s.fpcr⟩ := by
  have result := initializeConstants_effect s.cpu zeroWrite oneWrite
  obtain ⟨events, ran⟩ := fragment_replay controlStraightLine.1 pc loaded (result.2.2.2.1.trans live)
  exact ⟨events, framedReplay ran (decoderAllScalar base) s.fpcr⟩

theorem selectRoot_framed (base : BitVec 64) (s : FramedCPU)
    (live : s.cpu.status = .Running) (loaded : (program base).CodeLoaded s.cpu.mem)
    (correction : Bool)
    (pc : s.cpu.pc = base + (if correction then 528#64 else 404#64)) :
    let code := [selectRoot (if correction then 160 else 32)]
    ∃ events, FramedReplay (program base) s code events ⟨runDecoded code s.cpu, s.fpcr⟩ := by
  cases correction
  · obtain ⟨events, ran⟩ := fragment_replay controlStraightLine.2.1 pc loaded
      ((selectRoot_effect s.cpu 32 (by decide)).2.2.2.1.trans live)
    exact ⟨events, framedReplay ran (decoderAllScalar base) s.fpcr⟩
  · obtain ⟨events, ran⟩ := fragment_replay controlStraightLine.2.2.1 pc loaded
      ((selectRoot_effect s.cpu 160 (by decide)).2.2.2.1.trans live)
    exact ⟨events, framedReplay ran (decoderAllScalar base) s.fpcr⟩

theorem negativeZero_framed (base : BitVec 64) (s : FramedCPU)
    (pc : s.cpu.pc = base + 572#64) (live : s.cpu.status = .Running)
    (loaded : (program base).CodeLoaded s.cpu.mem) :
    ∃ events, FramedReplay (program base) s [negativeZero] events
      ⟨runDecoded [negativeZero] s.cpu, s.fpcr⟩ := by
  have checked : checkStraightLine program 572 [] = true := by decide +kernel
  obtain ⟨events, ran⟩ := controlSegmentReplay checked controlStraightLine.2.2.2.2.2.2
      (by decide) loaded pc pc live ((negativeZero_effect s.cpu).2.2.2.1.trans live)
  exact ⟨events, framedReplay ran (decoderAllScalar base) s.fpcr⟩

theorem outputCoordinates_framed (base : BitVec 64) (s : FramedCPU)
    (pc : s.cpu.pc = base + 620#64) (live : s.cpu.status = .Running)
    (loaded : (program base).CodeLoaded s.cpu.mem)
    (xRead : fieldReadable s.cpu 96) (yRead : fieldReadable s.cpu 0) (writes : outputWritable s.cpu) :
    ∃ events, FramedReplay (program base) s outputCoordinates events
      ⟨runDecoded outputCoordinates s.cpu, s.fpcr⟩ := by
  have result := outputCoordinates_effect s.cpu xRead yRead writes
  obtain ⟨events, ran⟩ := fragment_replay controlStraightLine.2.2.2.1 pc loaded (result.2.2.2.1.trans live)
  exact ⟨events, framedReplay ran (decoderAllScalar base) s.fpcr⟩

theorem success_framed (base : BitVec 64) (s : FramedCPU)
    (pc : s.cpu.pc = base + 704#64) (live : s.cpu.status = .Running)
    (loaded : (program base).CodeLoaded s.cpu.mem) :
    ∃ events, FramedReplay (program base) s success events ⟨runDecoded success s.cpu, s.fpcr⟩ := by
  have branchPC : (runDecoded (success.take 1) s.cpu).pc = base + 708#64 := by
    change s.cpu.pc + 4#64 = _
    rw [pc]
    bv_omega
  have checked := controlStraightLine.2.2.2.2.1
  have encoded := controlStraightLine.2.2.2.2.2.1
  obtain ⟨events, ran⟩ := controlSegmentReplay checked encoded (by decide) loaded pc branchPC
    live ((success_effect s.cpu).2.2.2.1.trans live)
  exact ⟨events, framedReplay ran (decoderAllScalar base) s.fpcr⟩



open Crypto.Poly1305.ARM64 (callerEnter callerLeave)

set_option maxRecDepth 16000 in
private theorem entryCertificates :
    checkStraightLine program 0 (callerEnter 352#12) = true ∧
    checkStraightLine program 32 (readInput ++ writeOrdinate) = true ∧
    checkStraightLine program 60 (rangeWords.take 2) = true ∧
      decodeAt program 68 = some (.bCond .NE 24#64) ∧
    checkStraightLine program 72 (rangeTop.take 2) = true ∧
      decodeAt program 80 = some (.bCond .NE 12#64) ∧
    checkStraightLine program 84 (rangeLow.take 1) = true ∧
      decodeAt program 88 = some (.bCond .CS 624#64) ∧
    checkStraightLine program 712 ((rejectStatus :: callerLeave 352#12).take 8) = true ∧
      decodeAt program 744 = some (.ret .lr) ∧
    checkStraightLine program 716 ((callerLeave 352#12).take 7) = true := by decide +kernel

theorem savedFrame_framed (base : BitVec 64) (s : FramedCPU) (pc : s.cpu.pc = base)
    (live : s.cpu.status = .Running) (loaded : (program base).CodeLoaded s.cpu.mem)
    (geometry : RangeInvocation s.cpu) :
    ∃ events, FramedReplay (program base) s (callerEnter 352#12) events ⟨savedFrame s.cpu, s.fpcr⟩ := by
  have atEntry : s.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨events, ran⟩ := fragment_replay entryCertificates.1 atEntry loaded
    ((savedFrame_shape s.cpu geometry).2.2.1.trans live)
  exact ⟨events, framedReplay ran (decoderAllScalar base) s.fpcr⟩

theorem preparedInput_framed (base : BitVec 64) (s : FramedCPU) (pc : s.cpu.pc = base)
    (live : s.cpu.status = .Running)
    (loaded : (program base).CodeLoaded (savedFrame s.cpu).mem) (geometry : RangeInvocation s.cpu) :
    ∃ events, FramedReplay (program base) ⟨savedFrame s.cpu, s.fpcr⟩ (readInput ++ writeOrdinate) events
      ⟨preparedInput (savedFrame s.cpu), s.fpcr⟩ := by
  have start := savedFrame_shape s.cpu geometry
  have atRead : (savedFrame s.cpu).pc = base + 32#64 := start.1.trans (congrArg (fun x => x + 32#64) pc)
  have right := preparedInput_range (savedFrame s.cpu)
    (by simpa using savedFrame_inputRead s.cpu geometry 0) (savedFrame_inputRead s.cpu geometry 1)
    (savedFrame_inputRead s.cpu geometry 2) (savedFrame_inputRead s.cpu geometry 3)
    (by simpa only [State.spAligned, start.2.1, frameArea] using geometry.localsAligned)
    (by simpa using savedFrame_ordinateWrite s.cpu geometry 0) (savedFrame_ordinateWrite s.cpu geometry 1)
    (savedFrame_ordinateWrite s.cpu geometry 2) (savedFrame_ordinateWrite s.cpu geometry 3)
  let a := runDecoded readInput (savedFrame s.cpu)
  have read := readInput_effect (savedFrame s.cpu)
    (by simpa using savedFrame_inputRead s.cpu geometry 0) (savedFrame_inputRead s.cpu geometry 1)
    (savedFrame_inputRead s.cpu geometry 2) (savedFrame_inputRead s.cpu geometry 3)
  have wrote := writeOrdinate_effect a
    (by simpa only [State.spAligned, show a.sp = _ from read.2.2.1, start.2.1, frameArea] using geometry.localsAligned)
    (by simpa [show a.sp = _ from read.2.2.1, show a.mem = _ from read.2.1] using savedFrame_ordinateWrite s.cpu geometry 0)
    (by simpa only [show a.sp = _ from read.2.2.1, show a.mem = _ from read.2.1] using savedFrame_ordinateWrite s.cpu geometry 1)
    (by simpa only [show a.sp = _ from read.2.2.1, show a.mem = _ from read.2.1] using savedFrame_ordinateWrite s.cpu geometry 2)
    (by simpa only [show a.sp = _ from read.2.2.1, show a.mem = _ from read.2.1] using savedFrame_ordinateWrite s.cpu geometry 3)
  have done : (runDecoded (readInput ++ writeOrdinate) (savedFrame s.cpu)).status = .Running := by
    rw [run_append]
    exact wrote.2.2.2.1.trans (read.2.2.2.1.trans (start.2.2.1.trans live))
  obtain ⟨events, ran⟩ := fragment_replay entryCertificates.2.1 atRead loaded done
  rw [run_append] at ran
  exact ⟨events, framedReplay ran (decoderAllScalar base) s.fpcr⟩


private theorem rangeWords_prefix (s : State) :
    (runDecoded (rangeWords.take 2) s).pc = s.pc + 8#64 ∧
    (runDecoded (rangeWords.take 2) s).status = s.status := by
  constructor
  · change s.pc + 4#64 + 4#64 = s.pc + 8#64
    bv_omega
  · rfl

private theorem rangeTop_prefix (s : State) :
    (runDecoded (rangeTop.take 2) s).pc = s.pc + 8#64 ∧
    (runDecoded (rangeTop.take 2) s).status = s.status := by
  constructor
  · change s.pc + 4#64 + 4#64 = s.pc + 8#64
    bv_omega
  · rfl

private theorem rangeLow_prefix (s : State) :
    (runDecoded (rangeLow.take 1) s).pc = s.pc + 4#64 ∧
    (runDecoded (rangeLow.take 1) s).status = s.status := ⟨rfl, rfl⟩

def rangeCode (s : State) : List Instr :=
  let words := runDecoded rangeWords s
  if words.pc = s.pc + 12#64 then
    let top := runDecoded rangeTop words
    if top.pc = s.pc + 24#64 then (rangeWords ++ rangeTop) ++ rangeLow else rangeWords ++ rangeTop
  else rangeWords

def rangeWordState (s : FramedCPU) : FramedCPU :=
  ⟨runDecoded rangeWords s.cpu, s.fpcr⟩

def rangeTopState (s : FramedCPU) : FramedCPU :=
  ⟨runDecoded rangeTop (rangeWordState s).cpu, s.fpcr⟩

def rangeLowState (s : FramedCPU) : FramedCPU :=
  ⟨runDecoded rangeLow (rangeTopState s).cpu, s.fpcr⟩

inductive RangeReplay (base : BitVec 64) (s : FramedCPU) : List InstructionObservation → Prop where
  | words {a : List InstructionObservation}
      (first : FramedReplay (program base) s rangeWords a (rangeWordState s))
      (done : (rangeWordState s).cpu.pc ≠ s.cpu.pc + 12#64) : RangeReplay base s a
  | top {a b : List InstructionObservation}
      (first : FramedReplay (program base) s rangeWords a (rangeWordState s))
      (more : (rangeWordState s).cpu.pc = s.cpu.pc + 12#64)
      (second : FramedReplay (program base) (rangeWordState s) rangeTop b (rangeTopState s))
      (done : (rangeTopState s).cpu.pc ≠ s.cpu.pc + 24#64) : RangeReplay base s (a ++ b)
  | low {a b c : List InstructionObservation}
      (first : FramedReplay (program base) s rangeWords a (rangeWordState s))
      (more : (rangeWordState s).cpu.pc = s.cpu.pc + 12#64)
      (second : FramedReplay (program base) (rangeWordState s) rangeTop b (rangeTopState s))
      (last : (rangeTopState s).cpu.pc = s.cpu.pc + 24#64)
      (third : FramedReplay (program base) (rangeTopState s) rangeLow c (rangeLowState s)) :
      RangeReplay base s (a ++ b ++ c)

set_option maxHeartbeats 3000000 in
theorem runRange_framed (base : BitVec 64) (s : FramedCPU) (pc : s.cpu.pc = base + 60#64)
    (live : s.cpu.status = .Running) (loaded : (program base).CodeLoaded s.cpu.mem) :
    ∃ events, FramedReplay (program base) s (rangeCode s.cpu) events ⟨runRange s.cpu, s.fpcr⟩ ∧
      (rangeCode s.cpu).length ≤ 8 ∧ RangeReplay base s events := by
  let words := runDecoded rangeWords s.cpu
  have first := words_effect s.cpu
  have firstLive : words.status = .Running := first.2.2.2.1.trans live
  have wordBranch : (runDecoded (rangeWords.take 2) s.cpu).pc = base + 68#64 := by
    rw [(rangeWords_prefix s.cpu).1, pc]
    bv_omega
  obtain ⟨a, firstRun⟩ := controlSegmentReplay entryCertificates.2.2.1 entryCertificates.2.2.2.1
    (by decide) loaded pc wordBranch ((rangeWords_prefix s.cpu).2.trans live) firstLive
  change Replay (program base) s.cpu rangeWords a words at firstRun
  unfold runRange rangeCode
  dsimp only
  by_cases more : (runDecoded rangeWords s.cpu).pc = s.cpu.pc + 12#64
  · let top := runDecoded rangeTop words
    have second := top_effect words
    have secondLive : top.status = .Running := second.2.2.2.1.trans firstLive
    have topPC : words.pc = base + 72#64 := by change (runDecoded rangeWords s.cpu).pc = _; rw [more, pc]; bv_omega
    have topBranch : (runDecoded (rangeTop.take 2) words).pc = base + 80#64 := by
      rw [(rangeTop_prefix words).1, topPC]
      bv_omega
    have topCode : (program base).CodeLoaded words.mem := first.2.1.symm ▸ loaded
    obtain ⟨b, secondRun⟩ := controlSegmentReplay entryCertificates.2.2.2.2.1
      entryCertificates.2.2.2.2.2.1 (by decide) topCode topPC topBranch
      ((rangeTop_prefix words).2.trans firstLive) secondLive
    change Replay (program base) words rangeTop b top at secondRun
    by_cases last : (runDecoded rangeTop (runDecoded rangeWords s.cpu)).pc = s.cpu.pc + 24#64
    · simp only [if_pos last, if_pos more]
      have third := low_effect top
      have lowPC : top.pc = base + 84#64 := by change (runDecoded rangeTop (runDecoded rangeWords s.cpu)).pc = _; rw [last, pc]; bv_omega
      have lowBranch : (runDecoded (rangeLow.take 1) top).pc = base + 88#64 := by
        rw [(rangeLow_prefix top).1, lowPC]
        bv_omega
      have lowCode : (program base).CodeLoaded top.mem := second.2.1.symm ▸ topCode
      obtain ⟨c, thirdRun⟩ := controlSegmentReplay entryCertificates.2.2.2.2.2.2.1
        entryCertificates.2.2.2.2.2.2.2.1 (by decide) lowCode lowPC lowBranch
        ((rangeLow_prefix top).2.trans secondLive) (third.2.2.2.trans secondLive)
      change Replay (program base) top rangeLow c (runDecoded rangeLow top) at thirdRun
      exact ⟨_, framedReplay ((firstRun.append secondRun).append thirdRun) (decoderAllScalar base) s.fpcr, by decide +kernel,
        .low (framedReplay firstRun (decoderAllScalar base) s.fpcr) more
          (framedReplay secondRun (decoderAllScalar base) s.fpcr) last
          (framedReplay thirdRun (decoderAllScalar base) s.fpcr)⟩
    · simp only [if_neg last, if_pos more]
      exact ⟨_, framedReplay (firstRun.append secondRun) (decoderAllScalar base) s.fpcr, by decide +kernel,
        .top (framedReplay firstRun (decoderAllScalar base) s.fpcr) more
          (framedReplay secondRun (decoderAllScalar base) s.fpcr) last⟩
  · simp only [if_neg more]
    exact ⟨_, framedReplay firstRun (decoderAllScalar base) s.fpcr, by decide +kernel,
      .words (framedReplay firstRun (decoderAllScalar base) s.fpcr) more⟩


open Crypto.Poly1305.ARM64 (releaseLocals release_locals leave_caller)
open Crypto.HMACSHA256.ARM64 (restoreCode restoreRegs restoreState)

private theorem fixedPairShape (s : State) (lo hi : BitVec 5) (offset : BitVec 64)
    (aligned : s.spAligned = true)
    (first : s.mem.canRead (s.sp + offset) 8 = true)
    (second : s.mem.canRead (s.sp + offset + 8#64) 8 = true)
    (loValid : lo ≠ 31#5) (hiValid : hi ≠ 31#5) :
    let t := execute (.ldp .W64 false (.gpr lo) (.gpr hi) (.Offset .sp offset)) s
    t.pc = s.pc + 4#64 ∧ t.status = s.status ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  rw [BitVec.add_assoc] at second
  simp [execute, execInstWithSvc, execLdp, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.readSized, State.advancePC,
    State.writeReg64, State.writeReg, aligned, first, second, loValid, hiValid, BitVec.add_assoc]

private theorem postPairShape (s : State) (aligned : s.spAligned = true)
    (first : s.mem.canRead s.sp 8 = true) (second : s.mem.canRead (s.sp + 8#64) 8 = true) :
    let t := execute (.ldp .W64 false .x29 .lr (.PostIndex .sp 96#64)) s
    t.pc = s.pc + 4#64 ∧ t.status = s.status := by
  simp [execute, execInstWithSvc, execLdp, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.readSized, State.advancePC, State.readReg,
    State.writeReg64, State.writeReg, Reg.x29, Reg.lr, aligned, first, second, BitVec.add_assoc]

private theorem restorePrefix (s : State) (aligned : s.spAligned = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded ((restoreCode 96#64).take 6) s).pc = s.pc + 24#64 ∧
    (runDecoded ((restoreCode 96#64).take 6) s).status = s.status := by
  let s1 := execute (.ldp .W64 false .x27 .x28 (.Offset .sp 80#64)) s
  obtain ⟨pc1, live1, stepMem1, stepSP1⟩ := fixedPairShape s 27#5 28#5 80#64 aligned
    (canRead 10) (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using canRead 11) (by decide) (by decide)
  have mem1 : s1.mem = s.mem := stepMem1
  have stk1 : s1.sp = s.sp := stepSP1
  let s2 := execute (.ldp .W64 false .x25 .x26 (.Offset .sp 64#64)) s1
  obtain ⟨pc2, live2, stepMem2, stepSP2⟩ := fixedPairShape s1 25#5 26#5 64#64 (by simpa only [State.spAligned, stk1] using aligned)
    (by simpa only [mem1, stk1] using canRead 8) (by simpa only [mem1, stk1, BitVec.add_assoc, BitVec.reduceAdd] using canRead 9) (by decide) (by decide)
  have mem2 : s2.mem = s.mem := stepMem2.trans mem1
  have stk2 : s2.sp = s.sp := stepSP2.trans stk1
  let s3 := execute (.ldp .W64 false .x23 .x24 (.Offset .sp 48#64)) s2
  obtain ⟨pc3, live3, stepMem3, stepSP3⟩ := fixedPairShape s2 23#5 24#5 48#64 (by simpa only [State.spAligned, stk2] using aligned)
    (by simpa only [mem2, stk2] using canRead 6) (by simpa only [mem2, stk2, BitVec.add_assoc, BitVec.reduceAdd] using canRead 7) (by decide) (by decide)
  have mem3 : s3.mem = s.mem := stepMem3.trans mem2
  have stk3 : s3.sp = s.sp := stepSP3.trans stk2
  let s4 := execute (.ldp .W64 false .x21 .x22 (.Offset .sp 32#64)) s3
  obtain ⟨pc4, live4, stepMem4, stepSP4⟩ := fixedPairShape s3 21#5 22#5 32#64 (by simpa only [State.spAligned, stk3] using aligned)
    (by simpa only [mem3, stk3] using canRead 4) (by simpa only [mem3, stk3, BitVec.add_assoc, BitVec.reduceAdd] using canRead 5) (by decide) (by decide)
  have mem4 : s4.mem = s.mem := stepMem4.trans mem3
  have stk4 : s4.sp = s.sp := stepSP4.trans stk3
  let s5 := execute (.ldp .W64 false .x19 .x20 (.Offset .sp 16#64)) s4
  obtain ⟨pc5, live5, stepMem5, stepSP5⟩ := fixedPairShape s4 19#5 20#5 16#64 (by simpa only [State.spAligned, stk4] using aligned)
    (by simpa only [mem4, stk4] using canRead 2) (by simpa only [mem4, stk4, BitVec.add_assoc, BitVec.reduceAdd] using canRead 3) (by decide) (by decide)
  have mem5 : s5.mem = s.mem := stepMem5.trans mem4
  have stk5 : s5.sp = s.sp := stepSP5.trans stk4
  let s6 := execute (.ldp .W64 false .x29 .lr (.PostIndex .sp 96#64)) s5
  obtain ⟨pc6, live6⟩ := postPairShape s5 (by simpa only [State.spAligned, stk5] using aligned)
    (by simpa [mem5, stk5] using canRead 0) (by simpa only [mem5, stk5] using canRead 1)
  change s6.pc = _ ∧ s6.status = _
  constructor
  · rw [show s6.pc = s5.pc + 4#64 from pc6, show s5.pc = s4.pc + 4#64 from pc5,
      show s4.pc = s3.pc + 4#64 from pc4, show s3.pc = s2.pc + 4#64 from pc3,
      show s2.pc = s1.pc + 4#64 from pc2, show s1.pc = s.pc + 4#64 from pc1]
    bv_omega
  · exact live6.trans (live5.trans (live4.trans (live3.trans (live2.trans live1))))

private theorem leavePrefix (s : State)
    (aligned : (((s.sp + 352#64) &&& 15#64) == 0#64) = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead (s.sp + 352#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded ((callerLeave 352#12).take 7) s).pc = s.pc + 28#64 ∧
    (runDecoded ((callerLeave 352#12).take 7) s).status = s.status := by
  change (runDecoded ((restoreCode 96#64).take 6)
    (execute (Crypto.Poly1305.ARM64.addImm .sp .sp 352#12) s)).pc = _ ∧
    (runDecoded ((restoreCode 96#64).take 6) (execute (Crypto.Poly1305.ARM64.addImm .sp .sp 352#12) s)).status = _
  rw [release_locals]
  have values := restorePrefix (releaseLocals s 352#12) aligned canRead
  exact ⟨by rw [values.1]; change (s.pc + 4#64) + 24#64 = _; bv_omega, values.2⟩

set_option maxHeartbeats 2000000 in
theorem callerLeave_framed (base : BitVec 64) (s : FramedCPU)
    (pc : s.cpu.pc = base + 716#64) (live : s.cpu.status = .Running)
    (code : (program base).CodeLoaded s.cpu.mem)
    (aligned : (((s.cpu.sp + 352#64) &&& 15#64) == 0#64) = true)
    (canRead : ∀ i : Fin 12, s.cpu.mem.canRead (s.cpu.sp + 352#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ∃ events, FramedReplay (program base) s (callerLeave 352#12) events
      ⟨runDecoded (callerLeave 352#12) s.cpu, s.fpcr⟩ := by
  have reached := leavePrefix s.cpu aligned canRead
  have ret : (runDecoded ((callerLeave 352#12).take 7) s.cpu).pc = base + 744#64 := by
    rw [reached.1, pc]
    bv_omega
  have final : (runDecoded (callerLeave 352#12) s.cpu).status = .Running := by
    have result := leave_caller s.cpu 352#12 aligned canRead
    exact (congrArg State.status result).trans live
  obtain ⟨events, replay⟩ := controlSegmentReplay (front := (callerLeave 352#12).take 7) entryCertificates.2.2.2.2.2.2.2.2.2.2
    entryCertificates.2.2.2.2.2.2.2.2.2.1 (by decide) code pc ret (reached.2.trans live) final
  exact ⟨events, framedReplay replay (decoderAllScalar base) s.fpcr⟩

set_option maxHeartbeats 2000000 in
theorem rejectReturn_framed (base : BitVec 64) (s : FramedCPU)
    (pc : s.cpu.pc = base + 712#64) (live : s.cpu.status = .Running)
    (code : (program base).CodeLoaded s.cpu.mem)
    (aligned : (((s.cpu.sp + 352#64) &&& 15#64) == 0#64) = true)
    (canRead : ∀ i : Fin 12, s.cpu.mem.canRead (s.cpu.sp + 352#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ∃ events, FramedReplay (program base) s (rejectStatus :: callerLeave 352#12) events
      ⟨runDecoded (rejectStatus :: callerLeave 352#12) s.cpu, s.fpcr⟩ := by
  let ready := execute rejectStatus s.cpu
  have reached := leavePrefix ready aligned canRead
  have ret : (runDecoded ((rejectStatus :: callerLeave 352#12).take 8) s.cpu).pc = base + 744#64 := by
    change (runDecoded ((callerLeave 352#12).take 7) ready).pc = _
    rw [reached.1, show ready.pc = s.cpu.pc + 4#64 from rfl, pc]
    bv_omega
  have final := (rejectReturn_effect s.cpu aligned canRead).2.2.1.trans live
  obtain ⟨events, replay⟩ := controlSegmentReplay (front := (rejectStatus :: callerLeave 352#12).take 8) entryCertificates.2.2.2.2.2.2.2.2.1
    entryCertificates.2.2.2.2.2.2.2.2.2.1 (by decide) code pc ret (reached.2.trans live) final
  exact ⟨events, framedReplay replay (decoderAllScalar base) s.fpcr⟩

end Crypto.Ed25519.PointDecode.ARM64
