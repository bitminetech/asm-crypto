import Proofs.Ed25519PointDecode.ARM64Stages
import Proofs.Ed25519PointDecode.RISCV64SignControl

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64 Crypto.Baseline
open PointEncode (Encoding)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.PointEncode.ARM64 (heldField)
open EthLib.Base.ByteOrder (ofLE)

def signPC (choice : Option Bool) : BitVec 64 :=
  match choice with
  | none => 712#64
  | some false => 620#64
  | some true => 592#64

def beforeParity (x : Encoding) : List Segment :=
  if ofLE x = 0 then [edge .nonzero 572#64, edge .negative 576#64] else [edge .nonzero 576#64]

def signControlSegments (bit : Nat) (x : Encoding) : List Segment :=
  match RISCV64.chooseSign bit x with
  | none => [edge .nonzero 572#64, edge .negative 712#64]
  | some false => beforeParity x ++ [edge .parity 620#64]
  | some true => beforeParity x ++ [edge .parity 592#64]

def signFinishSegments (bit : Nat) (x : Encoding) : List Segment :=
  match RISCV64.chooseSign bit x with
  | some true => [ordinaryField ⟨20, by decide⟩, ordinaryField ⟨21, by decide⟩]
  | _ => []

def signSegments (bit : Nat) (x : Encoding) : List Segment :=
  signControlSegments bit x ++ signFinishSegments bit x

private theorem zeroValue : ofLE PointDecode.zero = 0 := by decide +kernel

attribute [local irreducible] PointDecode.freeze PointDecode.mul candidateCalls in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem runSignControl {base : BitVec 64} {s : FramedCPU} {x : Encoding} {bit : Nat}
    (c : PrefixContext base s.cpu) (pc : s.cpu.pc = base + 544#64) (live : s.cpu.status = .Running)
    (root : fieldAt s.cpu (localField s.cpu 96).base = x)
    (sign : (s.cpu.readReg64 .x20).toNat = bit) (binary : bit ≤ 1) :
    ∃ out events, DecoderStep base s out events ∧ events.length ≤ 12 ∧ out.cpu.mem = s.cpu.mem ∧
      out.cpu.pc = base + signPC (RISCV64.chooseSign bit x) ∧
      ObservationFlow base s.cpu.sp (signControlSegments bit x) events := by
  let nonzero : FramedCPU := ⟨runDecoded nonzeroCheck s.cpu, s.fpcr⟩
  have read := c.slots.readField 96 (by decide)
  obtain ⟨front, nonzeroPath⟩ := nonzeroCheck_framed base s pc live c.wrapper c.slots.aligned read
  obtain ⟨branchPC, nonzeroMem, nonzeroSP, nonzeroLive, nonzeroOutput, nonzeroSign, _⟩ :=
    nonzeroCheck_effect s.cpu c.slots.aligned read
  have tested : DecoderStep base s nonzero front :=
    .control nonzeroPath (nonzeroLive.trans live) nonzeroMem nonzeroSP nonzeroOutput nonzeroSign
  have checkedPC : nonzero.cpu.pc = s.cpu.pc + (if fieldOr s.cpu 96 ≠ 0#64 then 32#64 else 28#64) := branchPC
  have nonzeroTrace {target : BitVec 64} (next : nonzero.cpu.pc = base + target) :
      ObservationFlow base s.cpu.sp [edge .nonzero target] front :=
    .single (ControlTrace.branchAt .nonzero nonzeroPath pc rfl rfl next nonzeroSP)
  have zeroIff : fieldOr s.cpu 96 = 0#64 ↔ ofLE x = 0 := by
    rw [fieldOr_eq_zero, root, ← zeroValue]
    exact ⟨congrArg ofLE, RISCV64.exactFieldBytes⟩
  have parity {entry : FramedCPU} {events : List InstructionObservation}
      (step : DecoderStep base s entry events) (count : events.length ≤ 8) (memory : entry.cpu.mem = s.cpu.mem)
      (site : entry.cpu.pc = base + 576#64) (noNegZero : ¬(ofLE x = 0 ∧ bit = 1))
      (observed : ObservationFlow base s.cpu.sp (beforeParity x) events) :
      ∃ out events, DecoderStep base s out events ∧ events.length ≤ 12 ∧ out.cpu.mem = s.cpu.mem ∧
        out.cpu.pc = base + signPC (RISCV64.chooseSign bit x) ∧
        ObservationFlow base s.cpu.sp (signControlSegments bit x) events := by
    have here := step.readField c
    have bytes : entry.cpu.mem.canRead (entry.cpu.sp + 96#64) 8 = true := here.slots.readField 96 (by decide) 0
    obtain ⟨back, path⟩ := parityCheck_framed base entry site step.live here.wrapper here.slots.aligned bytes
    obtain ⟨finalPC, finalMem, finalSP, finalLive, finalOutput, finalSign, _⟩ :=
      parityCheck_effect entry.cpu here.slots.aligned bytes
    let final : FramedCPU := ⟨runDecoded parityCheck entry.cpu, entry.fpcr⟩
    have backStep : DecoderStep base entry final back :=
      .control path (finalLive.trans step.live) finalMem finalSP finalOutput finalSign
    have value : fieldAt entry.cpu (localField entry.cpu 96).base = x := by
      simpa only [localField, step.stack, fieldAt_memory memory] using root
    have natSign : (entry.cpu.readReg64 .x20).toNat = bit := (congrArg BitVec.toNat step.sign).trans sign
    have parityEq : fieldWord entry.cpu 96 &&& 1#64 = entry.cpu.readReg64 .x20 ↔ ofLE x % 2 = bit := by
      rw [← BitVec.toNat_inj, natSign, ← value, fieldAt_parity]
      have low (w : BitVec 64) : (w &&& 1#64).toNat = w.toNat % 2 := by
        change (w &&& 1#64).toNat = w.toNat % 2 ^ 1
        rw [← BitVec.toNat_setWidth (i := 1)]
        have mask : w &&& 1#64 = (w.setWidth 1).zeroExtend 64 := by bv_kernel
        rw [mask]
        exact BitVec.toNat_setWidth_of_le (by decide)
      rw [low]
    have pcEnd : final.cpu.pc = entry.cpu.pc +
      (if fieldWord entry.cpu 96 &&& 1#64 = entry.cpu.readReg64 .x20 then 44#64 else 16#64) := finalPC
    have bound : (events ++ back).length ≤ 12 := by
      have tail := path.count
      change back.length = 4 at tail
      rw [List.length_append]
      omega
    have observedAt {target : BitVec 64} (finish : final.cpu.pc = base + target) :
        ObservationFlow base s.cpu.sp (beforeParity x ++ [edge .parity target]) (events ++ back) :=
      observed.append (.single (ControlTrace.branchAt .parity path site step.stack rfl
        finish (finalSP.trans step.stack)))
    unfold signControlSegments
    rw [RISCV64.chooseSign, if_neg noNegZero]
    by_cases equal : ofLE x % 2 = bit
    · have finish : final.cpu.pc = base + 620#64 := by
        rw [pcEnd, if_pos (parityEq.mpr equal), site, BitVec.add_assoc]; rfl
      rw [if_pos equal]
      exact ⟨final, _, step.append backStep, bound, finalMem.trans memory, finish, observedAt finish⟩
    · have finish : final.cpu.pc = base + 592#64 := by
        rw [pcEnd, if_neg (fun h => equal (parityEq.mp h)), site, BitVec.add_assoc]; rfl
      rw [if_neg equal]
      exact ⟨final, _, step.append backStep, bound, finalMem.trans memory, finish, observedAt finish⟩
  by_cases zero : ofLE x = 0
  · have zeroField := zeroIff.mpr zero
    have zeroPC : nonzero.cpu.pc = base + 572#64 := by
      rw [checkedPC, if_neg (not_not_intro zeroField), pc, BitVec.add_assoc]
      exact congrArg (fun n => base + n) (by decide +kernel : 544#64 + 28#64 = 572#64)
    let checked : FramedCPU := ⟨runDecoded [negativeZero] nonzero.cpu, nonzero.fpcr⟩
    obtain ⟨more, negativePath⟩ := negativeZero_framed base nonzero zeroPC tested.live (tested.readField c).wrapper
    obtain ⟨negativePC, negativeMem, negativeSP, negativeLive, negativeRegs⟩ := negativeZero_effect nonzero.cpu
    have reg (r : BitVec 5) : checked.cpu.readReg64 (.gpr r) = nonzero.cpu.readReg64 (.gpr r) := by
      change (if r == 31#5 then 0#64 else checked.cpu.regs.read r) =
        (if r == 31#5 then 0#64 else nonzero.cpu.regs.read r)
      rw [show checked.cpu.regs = nonzero.cpu.regs from negativeRegs]
    have checkedStep : DecoderStep base nonzero checked more := .control negativePath
      (negativeLive.trans tested.live) negativeMem negativeSP (reg 19#5) (reg 20#5)
    have complete := tested.append checkedStep
    have negativePC' : checked.cpu.pc = nonzero.cpu.pc +
        (if nonzero.cpu.readReg64 .x20 ≠ 0#64 then 140#64 else 4#64) := negativePC
    have negativeTrace {target : BitVec 64} (next : checked.cpu.pc = base + target) :
        ObservationFlow base s.cpu.sp [edge .negative target] more :=
      .single (ControlTrace.branchAt .negative negativePath zeroPC nonzeroSP rfl next (negativeSP.trans nonzeroSP))
    have signNat : (nonzero.cpu.readReg64 .x20).toNat = bit := (congrArg BitVec.toNat tested.sign).trans sign
    by_cases isOne : bit = 1
    · have nonzeroBit : nonzero.cpu.readReg64 .x20 ≠ 0#64 := by
        intro h
        rw [h, isOne] at signNat
        contradiction
      have finish : checked.cpu.pc = base + 712#64 := by
        rw [negativePC', if_pos nonzeroBit, zeroPC, BitVec.add_assoc]; rfl
      unfold signControlSegments
      rw [RISCV64.chooseSign, if_pos ⟨zero, isOne⟩]
      refine ⟨checked, _, complete, ?_, negativeMem.trans nonzeroMem, finish,
        (nonzeroTrace zeroPC).append (negativeTrace finish)⟩
      simp only [List.length_append, nonzeroPath.count, negativePath.count]
      decide +kernel
    · have zeroBit : nonzero.cpu.readReg64 .x20 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [signNat]
        change bit = 0
        omega
      have site : checked.cpu.pc = base + 576#64 := by
        rw [negativePC', if_neg (not_not_intro zeroBit), zeroPC, BitVec.add_assoc]
        exact congrArg (fun n => base + n) (by decide +kernel : 572#64 + 4#64 = 576#64)
      apply parity complete (by simp only [List.length_append, nonzeroPath.count, negativePath.count]; decide +kernel)
        (negativeMem.trans nonzeroMem) site (fun h => isOne h.2)
      rw [beforeParity, if_pos zero]
      exact (nonzeroTrace zeroPC).append (negativeTrace site)
  · have site : nonzero.cpu.pc = base + 576#64 := by
      rw [checkedPC, if_pos (fun h => zero (zeroIff.mp h)), pc, BitVec.add_assoc]
      exact congrArg (fun n => base + n) (by decide +kernel : 544#64 + 32#64 = 576#64)
    apply parity tested (by rw [nonzeroPath.count]; decide +kernel) nonzeroMem site (fun h => zero h.1)
    rw [beforeParity, if_neg zero]
    exact nonzeroTrace site


def literalEncoding (off : Nat) : Encoding :=
  ((Argument.literal off).shared).value RISCV64.fieldOperations (fun _ => PointDecode.zero) 0

theorem FieldStore.literalValue {base : BitVec 64} {s : State} {fields : RISCV64.Fields Encoding}
    (store : FieldStore base s fields) (off : Nat) (valid : LiteralSlot off) :
    fieldAt s (literalField base off).base = literalEncoding off :=
  store.literals off valid

theorem FieldStore.fromMemory {base : BitVec 64} {s : State}
    (literal : ∀ off, LiteralSlot off → fieldAt s (literalField base off).base = literalEncoding off) :
    FieldStore base s (fun off => fieldAt s (localField s off).base) := by
  constructor
  · intro off _
    rfl
  · intro off valid
    simpa only [literalEncoding, Argument.shared, RISCV64.Argument.value] using literal off valid

attribute [local irreducible] PointDecode.freeze PointDecode.mul PointDecode.sub in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem runSign {base : BitVec 64} {s : FramedCPU} {x y : Encoding} {bit : Nat}
    (c : PrefixContext base s.cpu) (pc : s.cpu.pc = base + 544#64) (live : s.cpu.status = .Running)
    (root : fieldAt s.cpu (localField s.cpu 96).base = x)
    (ordinate : fieldAt s.cpu (localField s.cpu 0).base = y)
    (zeroSlot : fieldAt s.cpu (localField s.cpu 288).base = PointDecode.zero)
    (sign : (s.cpu.readReg64 .x20).toNat = bit) (binary : bit ≤ 1)
    {fields : RISCV64.Fields Encoding} (store : FieldStore base s.cpu fields) :
    ∃ out events, DecoderStep base s out events ∧ events.length ≤ 2 * (childInstructionBound + 8) + 12 ∧
      (match signCalls bit x with
      | none => out.cpu.pc = base + 712#64
      | some v => out.cpu.pc = base + 620#64 ∧ fieldAt out.cpu (localField out.cpu 96).base = v) ∧
      fieldAt out.cpu (localField out.cpu 0).base = y ∧
      ObservationFlow base s.cpu.sp (signSegments bit x) events := by
  obtain ⟨checked, _, front, frontCount, memory, site, observed⟩ := runSignControl c pc live root sign binary
  have keep (off : Nat) :
      fieldAt checked.cpu (localField checked.cpu off).base = fieldAt s.cpu (localField s.cpu off).base := by
    simp only [localField, front.stack, fieldAt_memory memory]
  have source := (keep 96).trans root
  have yBytes := (keep 0).trans ordinate
  rw [← RISCV64.chooseSign_reference]
  unfold signSegments signFinishSegments
  cases decideSign : RISCV64.chooseSign bit x with
  | none =>
    rw [decideSign] at site
    exact ⟨checked, _, front, by omega, site, yBytes, by simpa only [List.append_nil] using observed⟩
  | some negate =>
    rw [decideSign] at site
    cases negate with
    | false =>
      exact ⟨checked, _, front, by omega, ⟨site, source⟩, yBytes, by simpa only [List.append_nil] using observed⟩
    | true =>
      let subtract : Fin fieldStages.size := ⟨20, by decide⟩
      let freezeStage : Fin fieldStages.size := ⟨21, by decide⟩
      have checkedStore := store.keep memory front.stack
      let before (off : Nat) := fieldAt checked.cpu (localField checked.cpu off).base
      have rebound : FieldStore base checked.cpu before := FieldStore.fromMemory checkedStore.literalValue
      have here := front.readField c
      have subtractLocal : LocalStage subtract := by decide
      obtain ⟨afterSub, ⟨subtractRun⟩⟩ := here.stage (i := subtract) subtractLocal front.live site rebound.exponent
      have afterSubStore := rebound.update here subtractLocal subtractRun
      have subtractStep := subtractRun.local here.slots (by decide)
      have next := subtractStep.readField here
      have freezeLocal : LocalStage freezeStage := by decide
      obtain ⟨out, ⟨freezeRun⟩⟩ := next.stage (i := freezeStage) freezeLocal subtractRun.abi.running
        subtractRun.abi.returns afterSubStore.exponent
      have finishStore := afterSubStore.update next freezeLocal freezeRun
      have freezeStep := freezeRun.local next.slots (by decide)
      have outValue := finishStore.locals 96 (by decide)
      change fieldAt out.cpu (localField out.cpu 96).base =
        freeze (sub (fieldAt checked.cpu (localField checked.cpu 288).base)
          (fieldAt checked.cpu (localField checked.cpu 96).base)) at outValue
      have outY := finishStore.locals 0 (by decide)
      change fieldAt out.cpu (localField out.cpu 0).base = fieldAt checked.cpu (localField checked.cpu 0).base at outY
      rw [(keep 288).trans zeroSlot, source] at outValue
      refine ⟨out, _, (front.append subtractStep).append freezeStep, ?_,
        ⟨freezeRun.abi.returns, outValue⟩, outY.trans yBytes, ?_⟩
      swap
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using (observed.append (.single (ordinaryTrace subtractRun.observed front.stack
          (by decide) (by decide) (by decide)))).append (.single (ordinaryTrace freezeRun.observed
            (subtractStep.stack.trans front.stack) (by decide) (by decide) (by decide)))
      have a := subtractRun.count
      have b := freezeRun.count
      simp only [List.length_append]
      omega

end Crypto.Ed25519.PointDecode.ARM64
