import Proofs.SHA512Update.ARM64UnalignedTrace
import Proofs.SHA512Update.ARM64BufferAdmission

namespace Crypto.SHA512Update.ARM64
set_option maxRecDepth 16384

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses addWithCarry64_sub addWithCarry64_add carry64_sub_ge)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def unalignedConsume : List Arm64.Instr := [.addSubImm .W64 .SUB .x21 .x21 128#12 false]
def unalignedBack : List Arm64.Instr := [.b (-52#64)]

theorem unaligned_control_checked :
    checkStraightLine program 272 unalignedConsume = true ∧
    checkStraightLine program 292 unalignedBack = true := by decide +kernel

theorem unalignedCheck_effect (s : Arm64.State) :
    let t := runDecoded unalignedCheck s
    t.pc = s.pc + (if (s.readReg64 .x21).toNat < 128 then -60#64 else 8#64) ∧
    t.mem = s.mem ∧ t.regs = s.regs ∧ t.sp = s.sp ∧ t.status = s.status := by
  have carry := carry64_sub_ge (s.regs.regs 21#5) 128#64
  change (Arm64.AddWithCarry64 (s.regs.regs 21#5) 18446744073709551487#64 true).2.c =
    decide (128 ≤ (s.regs.regs 21#5).toNat) at carry
  by_cases small : (s.regs.regs 21#5).toNat < 128 <;>
    simp (config := {decide := true}) [unalignedCheck, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPState, Arm64.State.setPC,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.ConditionHolds, BitVec.add_assoc, carry,
      small, Nat.not_le.mpr, Nat.le_of_not_gt]

theorem unalignedSetup_effect (s : Arm64.State) :
    let t := runDecoded unalignedSetup s
    t.pc = s.pc + 8#64 ∧ t.readReg64 .x10 = 128#64 ∧
    t.readReg64 .x11 = s.readReg64 .x19 + 72#64 ∧ t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  simp (config := {decide := true}) [unalignedSetup, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.execMoveWide, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
    addWithCarry64_add, BitVec.add_assoc]

theorem unalignedConsume_effect (s : Arm64.State) :
    let t := runDecoded unalignedConsume s
    t.pc = s.pc + 4#64 ∧ t.readReg64 .x21 = s.readReg64 .x21 - 128#64 ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  have subtract := addWithCarry64_sub (s.regs.regs 21#5) 128#64
  change (Arm64.AddWithCarry64 (s.regs.regs 21#5) 18446744073709551487#64 true).1 = _ at subtract
  simp (config := {decide := true}) [unalignedConsume, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.readReg64,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read,
    Arm64.RegFile.write, subtract]

theorem unalignedBack_effect (s : Arm64.State) :
    runDecoded unalignedBack s = s.setPC (s.pc - 52#64) := by
  simp [unalignedBack, runDecoded, Arm64.execInstWithSvc, BitVec.sub_eq_add_neg]

def unalignedEvents (pc sp remaining : Word) : List Crypto.ARM64.Imported.InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, pc + (if remaining.toNat < 128 then -60#64 else 8#64), sp, sp, []⟩]

theorem unalignedCheck_observed (s : Arm64.State) :
    decodedEvents unalignedCheck s = unalignedEvents s.pc s.sp (s.readReg64 .x21) := by
  have exit := (unalignedCheck_effect s).1
  change
    [instructionObservation _ s, instructionObservation _ (runDecoded (unalignedCheck.take 1) s)] = _
  change
    ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
      ⟨s.pc + 4#64, (runDecoded unalignedCheck s).pc, s.sp, (runDecoded unalignedCheck s).sp, []⟩] : List Crypto.ARM64.Imported.InstructionObservation) = _
  rw [exit, (unalignedCheck_effect s).2.2.2.1]
  rfl

open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Blocks.ARM64.Caller (linkLocal)
open Crypto.SHA512Blocks.ARM64 (returned)

structure UnalignedPublic (s t : Arm64.State) : Prop where
  stack : s.sp = t.sp
  source : s.readReg64 .x20 = t.readReg64 .x20
  context : s.readReg64 .x19 = t.readReg64 .x19
  remaining : s.readReg64 .x21 = t.readReg64 .x21

attribute [local irreducible] unalignedPrefix
def copyStart (s : Arm64.State) := runDecoded unalignedSetup (runDecoded unalignedCheck s)
def callStart (s : Arm64.State) := runDecoded unalignedConsume (unalignedPrefix (copyStart s) 128)
def unalignedNext (s : Arm64.State) := runDecoded unalignedBack (returned (BufferSite.unaligned.enter (callStart s)) 1)

structure UnalignedStepGrants (base : Word) (s : Arm64.State) : Prop where
  pc : s.pc = base + 240#64
  live : s.status = .Running
  text : (program base).CodeLoaded s.mem
  remaining : 128 ≤ (s.readReg64 .x21).toNat
  copy : UnalignedCopyGrants (copyStart s)
  buffer : BufferGrants base (callStart s)

private theorem checkThenSetup {base s} (g : UnalignedStepGrants base s) :
    let u := copyStart s
    u.pc = base + 256#64 ∧ u.status = .Running ∧ u.sp = s.sp ∧
      u.readReg64 .x20 = s.readReg64 .x20 ∧ u.readReg64 .x11 = s.readReg64 .x19 + 72#64 ∧
      u.readReg64 .x19 = s.readReg64 .x19 ∧ u.readReg64 .x21 = s.readReg64 .x21 := by
  have ch := unalignedCheck_effect s
  have set := unalignedSetup_effect (runDecoded unalignedCheck s)
  have pc : (runDecoded unalignedCheck s).pc = base + 248#64 := by
    rw [ch.1, if_neg (Nat.not_lt_of_ge g.remaining), g.pc, BitVec.add_assoc]
    rfl
  have sp := set.2.2.2.2.2.2.1.trans ch.2.2.2.1
  have live := set.2.2.2.2.2.2.2.2.trans (ch.2.2.2.2.trans g.live)
  have eqRead (r : Arm64.Reg) (notSP : r ≠ .sp) : (runDecoded unalignedCheck s).readReg64 r = s.readReg64 r := by
    unfold Arm64.State.readReg64
    rw [ch.2.2.1, ch.2.2.2.1]
  refine ⟨?_, live, sp, set.2.2.2.2.1.trans (eqRead _ (by decide)),
    set.2.2.1.trans (congrArg (· + 72#64) (eqRead _ (by decide))),
    set.2.2.2.1.trans (eqRead _ (by decide)), set.2.2.2.2.2.1.trans (eqRead _ (by decide))⟩
  change (runDecoded unalignedSetup (runDecoded unalignedCheck s)).pc = _
  rw [set.1, pc, BitVec.add_assoc]
  rfl

private theorem callCursor {base s} (g : UnalignedStepGrants base s) :
    (callStart s).pc = base + 276#64 := by
  have view := unaligned_prefix_effect (copyStart s) g.copy 128 (by decide)
  have endPC : (unalignedPrefix (copyStart s) 128).pc = base + 272#64 := by
    rw [view.cursor, if_pos rfl, (checkThenSetup g).1, BitVec.add_assoc]
    rfl
  unfold callStart
  rw [(unalignedConsume_effect _).1, endPC, BitVec.add_assoc]
  rfl

private theorem checkThenSetup_matched {base s t} (a : UnalignedStepGrants base s)
    (b : UnalignedStepGrants base t) (same : UnalignedPublic s t) :
    ∃ es, Replay (program base) s (unalignedCheck ++ unalignedSetup) es (copyStart s) ∧
      Replay (program base) t (unalignedCheck ++ unalignedSetup) es (copyStart t) := by
  have setup {u} (g : UnalignedStepGrants base u) :
      ∃ e f, Replay (program base) u unalignedCheck e (runDecoded unalignedCheck u) ∧
        Replay (program base) (runDecoded unalignedCheck u) unalignedSetup f (copyStart u) := by
    have ch := unalignedCheck_effect u
    have pc : (runDecoded unalignedCheck u).pc = base + 248#64 := by
      rw [ch.1, if_neg (Nat.not_lt_of_ge g.remaining), g.pc, BitVec.add_assoc]; rfl
    obtain ⟨_, check⟩ := fragment_replay unaligned_checked.1 g.pc g.text (ch.2.2.2.2.trans g.live)
    obtain ⟨_, set⟩ := fragment_replay unaligned_checked.2.1 pc
      (check.keeps_code (checkStraightLine_permitted unaligned_checked.1) g.text) (checkThenSetup g).2.1
    exact ⟨_, _, check, set⟩
  obtain ⟨_, _, chA, setA⟩ := setup a
  obtain ⟨_, _, chB, setB⟩ := setup b
  have chSame : decodedEvents unalignedCheck s = decodedEvents unalignedCheck t := by
    rw [unalignedCheck_observed, unalignedCheck_observed, a.pc, b.pc, same.stack, same.remaining]
  have evCheck := chA.decoded_events.trans (chSame.trans chB.decoded_events.symm)
  have regs : PublicRegisters [] (runDecoded unalignedCheck s) (runDecoded unalignedCheck t) := by
    have stS := unalignedCheck_effect s
    have stT := unalignedCheck_effect t
    refine ⟨?_, stS.2.2.2.1.trans (same.stack.trans stT.2.2.2.1.symm), by simp⟩
    rw [stS.1, stT.1, a.pc, b.pc, same.remaining]
  have evSetup := (replay_public setA setB regs (by intro h; exact Bool.noConfusion h) (by decide +kernel)).1
  exact ⟨_, chA.append setA, (evCheck.symm ▸ chB).append (evSetup.symm ▸ setB)⟩

private theorem read_setPC (u : Arm64.State) (p : Word) (r : Arm64.Reg) :
    (u.setPC p).readReg64 r = u.readReg64 r := by cases r <;> rfl

private theorem consume_stack_status {base s} (g : UnalignedStepGrants base s) :
    (callStart s).sp = s.sp ∧ (callStart s).status = .Running ∧
      (callStart s).readReg64 .x20 = s.readReg64 .x20 + 128#64 ∧
      (callStart s).readReg64 .x19 = s.readReg64 .x19 ∧
      (callStart s).readReg64 .x21 = s.readReg64 .x21 - 128#64 := by
  have stage := checkThenSetup g
  have copy := unaligned_prefix_effect (copyStart s) g.copy 128 (by decide)
  have consume := unalignedConsume_effect (unalignedPrefix (copyStart s) 128)
  have cSp := copy.body.stack
  have cLive := copy.body.status
  have cSrc := copy.body.source
  have cCtx := copy.body.context
  simp only [Arm64.State.setPC] at cSp cLive
  simp only [read_setPC] at cSrc cCtx
  exact ⟨consume.2.2.2.2.1.trans (cSp.trans stage.2.2.1),
    consume.2.2.2.2.2.2.trans (cLive.trans stage.2.1),
    consume.2.2.2.1.trans (cSrc.trans (congrArg (· + 128#64) stage.2.2.2.1)),
    consume.2.2.1.trans (cCtx.trans stage.2.2.2.2.2.1),
    consume.2.1.trans (congrArg (· - 128#64) (copy.remaining.trans stage.2.2.2.2.2.2))⟩

private theorem copiedCursor {base s} (g : UnalignedStepGrants base s) :
    (unalignedPrefix (copyStart s) 128).pc = base + 272#64 := by
  have view := unaligned_prefix_effect (copyStart s) g.copy 128 (by decide)
  rw [view.cursor, if_pos rfl, (checkThenSetup g).1, BitVec.add_assoc]
  rfl

set_option maxHeartbeats 7000000 in
theorem unaligned_step_matched {base s t} (a : UnalignedStepGrants base s)
    (b : UnalignedStepGrants base t) (same : UnalignedPublic s t) :
    ∃ events, LinkedReplay s events (unalignedNext s) ∧ LinkedReplay t events (unalignedNext t) := by
  have startA := checkThenSetup a
  have startB := checkThenSetup b
  have sameSp := startA.2.2.1.trans (same.stack.trans startB.2.2.1.symm)
  have sameSrc := startA.2.2.2.1.trans (same.source.trans startB.2.2.2.1.symm)
  have sameDst := startA.2.2.2.2.1.trans ((congrArg (· + 72#64) same.context).trans startB.2.2.2.2.1.symm)
  obtain ⟨_, frontA, frontB⟩ := checkThenSetup_matched a b same
  have localFront := checkStraightLine_permitted unaligned_checked.1
  have frontForms : (unalignedCheck ++ unalignedSetup).all
      Crypto.Poly1305.ARM64.localInstruction = true := by
    rw [List.all_append, localFront, checkStraightLine_permitted unaligned_checked.2.1]
    rfl
  obtain ⟨_, copyA, copyB⟩ := unaligned_prefix_matched a.copy b.copy startA.1 startB.1
    (frontA.keeps_code frontForms a.text) (frontB.keeps_code frontForms b.text)
    startA.2.1 startB.2.1 sameSp sameSrc sameDst 128 (by decide)
  have allCopy := unaligned_local 128
  have pastA := frontA.append copyA
  have pastB := frontB.append copyB
  have pastForms : (unalignedCheck ++ unalignedSetup ++ unalignedCode 128).all
      Crypto.Poly1305.ARM64.localInstruction = true := by rw [List.all_append, frontForms, allCopy]; rfl
  have valuesA := consume_stack_status a
  have valuesB := consume_stack_status b
  obtain ⟨_, lenA⟩ := fragment_replay unaligned_control_checked.1 (copiedCursor a)
    (pastA.keeps_code pastForms a.text) valuesA.2.1
  obtain ⟨_, lenB⟩ := fragment_replay unaligned_control_checked.1 (copiedCursor b)
    (pastB.keeps_code pastForms b.text) valuesB.2.1
  have oldSp {u} (g : UnalignedStepGrants base u) :
      (unalignedPrefix (copyStart u) 128).sp = u.sp := by
    have cp := (unaligned_prefix_effect (copyStart u) g.copy 128 (by decide)).body.stack
    simp only [Arm64.State.setPC] at cp
    exact cp.trans (checkThenSetup g).2.2.1
  have oldSpA := oldSp a
  have oldSpB := oldSp b
  have regsLen : PublicRegisters [] (unalignedPrefix (copyStart s) 128) (unalignedPrefix (copyStart t) 128) :=
    ⟨(copiedCursor a).trans (copiedCursor b).symm, oldSpA.trans (same.stack.trans oldSpB.symm), by simp⟩
  have lenSame := (replay_public lenA lenB regsLen (by intro h; exact Bool.noConfusion h) (by decide +kernel)).1
  have lenForms := checkStraightLine_permitted unaligned_control_checked.1
  have allA := (LinkedReplay.from pastA (linkLocal pastForms)).append (LinkedReplay.from lenA (linkLocal lenForms))
  have allB := (LinkedReplay.from pastB (linkLocal pastForms)).append (lenSame.symm ▸ LinkedReplay.from lenB (linkLocal lenForms))
  have cutA := callCursor a
  have cutB := callCursor b
  have compA := BufferSite.unaligned.subcall a.buffer cutA valuesA.2.1
  have compB := BufferSite.unaligned.subcall b.buffer cutB valuesB.2.1
  obtain ⟨_, callA, callB, resA, resB⟩ := BufferSite.unaligned.matched cutA cutB valuesA.2.1 valuesB.2.1
    (allA.keepsCode a.text) (allB.keepsCode b.text)
    (valuesA.1.trans (same.stack.trans valuesB.1.symm))
    (valuesA.2.2.2.1.trans (same.context.trans valuesB.2.2.2.1.symm))
    compA compB
  have intoA := BufferSite.unaligned.enter_effect (callStart s) cutA
  have intoB := BufferSite.unaligned.enter_effect (callStart t) cutB
  have backPCa : (returned (BufferSite.unaligned.enter (callStart s)) 1).pc = base + 292#64 :=
    resA.returns.trans intoA.link
  have backPCb : (returned (BufferSite.unaligned.enter (callStart t)) 1).pc = base + 292#64 :=
    resB.returns.trans intoB.link
  have liveA : (returned (BufferSite.unaligned.enter (callStart s)) 1).status = .Running :=
    resA.running.trans (intoA.status.trans valuesA.2.1)
  have liveB : (returned (BufferSite.unaligned.enter (callStart t)) 1).status = .Running :=
    resB.running.trans (intoB.status.trans valuesB.2.1)
  have wholeA := allA.append callA
  have wholeB := allB.append callB
  have backLive (u : Arm64.State) (h : u.status = .Running) :
      (runDecoded unalignedBack u).status = .Running := by rw [unalignedBack_effect]; exact h
  obtain ⟨_, jumpA⟩ := fragment_replay unaligned_control_checked.2 backPCa (wholeA.keepsCode a.text) (backLive _ liveA)
  obtain ⟨_, jumpB⟩ := fragment_replay unaligned_control_checked.2 backPCb (wholeB.keepsCode b.text) (backLive _ liveB)
  have spA : (returned (BufferSite.unaligned.enter (callStart s)) 1).sp = s.sp := by
    rw [resA.stack, intoA.stack, valuesA.1]
  have spB : (returned (BufferSite.unaligned.enter (callStart t)) 1).sp = t.sp := by
    rw [resB.stack, intoB.stack, valuesB.1]
  have regsJump : PublicRegisters [] (returned (BufferSite.unaligned.enter (callStart s)) 1)
      (returned (BufferSite.unaligned.enter (callStart t)) 1) :=
    ⟨backPCa.trans backPCb.symm, spA.trans (same.stack.trans spB.symm), by simp⟩
  have jumpSame := (replay_public jumpA jumpB regsJump (by intro h; exact Bool.noConfusion h) (by decide +kernel)).1
  have jumpForms := linkLocal (checkStraightLine_permitted unaligned_control_checked.2)
  exact ⟨_, wholeA.append (LinkedReplay.from jumpA jumpForms),
    wholeB.append (jumpSame.symm ▸ LinkedReplay.from jumpB jumpForms)⟩

structure UnalignedStepResult (base : Word) (s out : Arm64.State) : Prop where
  stack : out.sp = s.sp
  source : out.readReg64 .x20 = s.readReg64 .x20 + 128#64
  context : out.readReg64 .x19 = s.readReg64 .x19
  remaining : out.readReg64 .x21 = s.readReg64 .x21 - 128#64
  remainingNat : (out.readReg64 .x21).toNat = (s.readReg64 .x21).toNat - 128
  pc : out.pc = base + 240#64

private theorem keepsRegs (u : Arm64.State) (r : Arm64.Reg) (inUse : r = .x19 ∨ r = .x20 ∨ r = .x21) :
    (BufferSite.unaligned.enter u).readReg64 r = u.readReg64 r := by
  rcases inUse with rfl | rfl | rfl <;> rfl

attribute [local irreducible] returned BufferSite.enter callStart

theorem unaligned_step_result {base s} (g : UnalignedStepGrants base s) :
    UnalignedStepResult base s (unalignedNext s) := by
  let u := callStart s
  let v := BufferSite.unaligned.enter u
  let w := returned v 1
  have next : unalignedNext s = w.setPC (w.pc - 52#64) := unalignedBack_effect w
  have values := consume_stack_status g
  have cursor := callCursor g
  have into := BufferSite.unaligned.enter_effect u cursor
  have result := (BufferSite.unaligned.subcall g.buffer cursor values.2.1).result
  have afterSp : w.sp = s.sp := by
    calc
      w.sp = v.sp := result.stack
      _ = u.sp := into.stack
      _ = s.sp := values.1
  have afterSource : w.readReg64 .x20 = s.readReg64 .x20 + 128#64 := by
    calc
      w.readReg64 .x20 = v.readReg64 .x20 := result.registers.regs 20#5 (by decide)
      _ = u.readReg64 .x20 := keepsRegs u .x20 (Or.inr (Or.inl rfl))
      _ = _ := values.2.2.1
  have afterCtx : w.readReg64 .x19 = s.readReg64 .x19 := by
    calc
      w.readReg64 .x19 = v.readReg64 .x19 := result.registers.regs 19#5 (by decide)
      _ = u.readReg64 .x19 := keepsRegs u .x19 (Or.inl rfl)
      _ = _ := values.2.2.2.1
  have afterRemaining : w.readReg64 .x21 = s.readReg64 .x21 - 128#64 := by
    calc
      w.readReg64 .x21 = v.readReg64 .x21 := result.registers.regs 21#5 (by decide)
      _ = u.readReg64 .x21 := keepsRegs u .x21 (Or.inr (Or.inr rfl))
      _ = _ := values.2.2.2.2
  have afterPC : w.pc = base + 292#64 := result.returns.trans into.link
  rw [next]
  constructor
  · exact afterSp
  · rw [read_setPC, afterSource]
  · rw [read_setPC, afterCtx]
  · rw [read_setPC, afterRemaining]
  · rw [read_setPC, afterRemaining, BitVec.toNat_sub_of_le]
    · rfl
    · exact g.remaining
  · rw [Arm64.State.setPC, afterPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl

def unalignedRounds (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | i + 1 => unalignedNext (unalignedRounds s i)

theorem unaligned_rounds_matched {base s t}
    (n : Nat) (same : UnalignedPublic s t)
    (a : ∀ i < n, UnalignedStepGrants base (unalignedRounds s i))
    (b : ∀ i < n, UnalignedStepGrants base (unalignedRounds t i))
    (liveS : s.status = .Running) (liveT : t.status = .Running) :
    ∃ events, LinkedReplay s events (unalignedRounds s n) ∧ LinkedReplay t events (unalignedRounds t n) ∧
      UnalignedPublic (unalignedRounds s n) (unalignedRounds t n) := by
  induction n with
  | zero => exact ⟨[], .nil _ liveS, .nil _ liveT, same⟩
  | succ i ih =>
    obtain ⟨_, pastA, pastB, matched⟩ := ih (fun j hj => a j (by omega)) (fun j hj => b j (by omega))
    have aa := a i (by omega)
    have bb := b i (by omega)
    obtain ⟨_, replayA, replayB⟩ := unaligned_step_matched aa bb matched
    have viewA := unaligned_step_result aa
    have viewB := unaligned_step_result bb
    exact ⟨_, pastA.append replayA, pastB.append replayB,
      ⟨viewA.stack.trans (matched.stack.trans viewB.stack.symm),
        viewA.source.trans ((congrArg (· + 128#64) matched.source).trans viewB.source.symm),
        viewA.context.trans (matched.context.trans viewB.context.symm),
        viewA.remaining.trans ((congrArg (· - 128#64) matched.remaining).trans viewB.remaining.symm)⟩⟩

end Crypto.SHA512Update.ARM64
