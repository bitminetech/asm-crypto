import Proofs.SHA512OneShot.ARM64FinalClearTrace
import Proofs.SHA512OneShot.ARM64PadBlockTrace
import Proofs.SHA512OneShot.ARM64CallerFinalizeFrontTrace
import Proofs.SHA512OneShot.ARM64CallerPreparedLength

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded address_delta loaded_fetch_of_fetch)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay decodeAt routineImage)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public checkPublicFragment)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (firstPadBlock)
open Crypto.SHA512Block.ARM64
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay linkedInstruction)

set_option maxRecDepth 8192 in
theorem finalBranchReplay {bytes : List (Array UInt8)} {base : Word} {s : Arm64.State} {off : Nat} {delta : Word}
    (checked : decodeAt (routineImage bytes) off = some (.bl delta)) (fits : off < 2^64)
    (pc : s.pc = base + BitVec.ofNat 64 off) (code : ((routineImage bytes) base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    Replay ((routineImage bytes) base) s [.bl delta] [instructionObservation (.bl delta) s]
      (runDecoded [.bl delta] s) := by
  have offset : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have decoded : ((routineImage bytes) base).fetch s.pc = some (.bl delta) := by
    change (((routineImage bytes) base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [offset]
    exact checked
  exact .step live decoded (loaded_fetch_of_fetch code decoded) (.nil _ live)

theorem blEvents_same {s t : Arm64.State} (delta : Word) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation (.bl delta) s = instructionObservation (.bl delta) t := by
  change (⟨s.pc, s.pc + delta, s.sp, s.sp, []⟩ : InstructionObservation) =
    ⟨t.pc, t.pc + delta, t.sp, t.sp, []⟩
  rw [pc, sp]

private def extraArgs := extraBlockCall.take 3

private theorem extraArgsView (s : Arm64.State) :
    (runDecoded extraArgs s).pc = s.pc + 12#64 ∧ (runDecoded extraArgs s).status = s.status := ⟨by
      change s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64
      rw [BitVec.add_assoc, BitVec.add_assoc]
      rfl, rfl⟩

set_option maxRecDepth 8192 in
private theorem extraCall_trace {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 92#64) (pcT : t.pc = base + 92#64)
    (textS : (seedFinalProgram base).CodeLoaded s.mem) (textT : (seedFinalProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (runDecoded extraBlockCall s) ∧
      LinkedReplay t es (runDecoded extraBlockCall t) ∧ es.length = 4 := by
  let u := runDecoded extraArgs s
  let v := runDecoded extraArgs t
  have va := extraArgsView s
  have vb := extraArgsView t
  have check : checkStraightLine seedFinalProgram 92 extraArgs = true := by decide +kernel
  obtain ⟨_, x⟩ := fragment_replay check pcS textS (va.2.trans liveS)
  obtain ⟨_, y⟩ := fragment_replay check pcT textT (vb.2.trans liveT)
  have agree : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sp, by simp⟩
  have matched := replay_public x y agree (by intro impossible; contradiction) (by decide +kernel)
  have siteA : u.pc = base + 104#64 := by rw [show u.pc = _ from va.1, pcS, BitVec.add_assoc]; rfl
  have siteB : v.pc = base + 104#64 := by rw [show v.pc = _ from vb.1, pcT, BitVec.add_assoc]; rfl
  have decoded : decodeAt seedFinalProgram 104 = some (.bl 136#64) := by decide +kernel
  have forms := checkStraightLine_permitted check
  have p := finalBranchReplay decoded (by decide) siteA (x.keeps_code forms textS) (va.2.trans liveS)
  have q := finalBranchReplay decoded (by decide) siteB (y.keeps_code forms textT) (vb.2.trans liveT)
  have same := blEvents_same 136#64 (siteA.trans siteB.symm) matched.2.stack
  have linked := localLinkedForms forms
  have branch : [Arm64.Instr.bl 136#64].all linkedInstruction = true := by decide +kernel
  exact ⟨_, (LinkedReplay.from x linked).append (LinkedReplay.from p branch),
    (matched.1.symm ▸ LinkedReplay.from y linked).append ((congrArg (fun e => [e]) same).symm ▸ LinkedReplay.from q branch), by
    rw [List.length_append, x.event_count]; rfl⟩

private theorem shortCheck : checkStraightLine seedFinalProgram 80 seedSkipCode = true := by decide +kernel

private def guardEvents (pc sp : Word) (short : Bool) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
    ⟨pc + 8#64, pc + (if short then 48#64 else 12#64), sp, sp, []⟩]

set_option maxRecDepth 8192 in
private theorem guardObserved (s : Arm64.State) (bytes : Word) (word : s.readReg64 .x9 = bytes) :
    decodedEvents seedSkipCode s = guardEvents s.pc s.sp (decide (bytes.toNat % 128 < 112)) := by
  have count : s.regs.regs 9#5 = bytes := word
  let n := bytes.toNat % 128
  have fit : n < 128 := Nat.mod_lt _ (by decide)
  have masked : bytes &&& 127#64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [Crypto.Reference.SHA512Digest.tailCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  have branch : Arm64.ConditionHolds .CC
      (Arm64.AddWithCarry64 (BitVec.ofNat 64 n) 18446744073709551503#64 true).2 = decide (n < 112) := by
    have each : ∀ i : Fin 128, Arm64.ConditionHolds .CC
        (Arm64.AddWithCarry64 (BitVec.ofNat 64 i.val) 18446744073709551503#64 true).2 = decide (i.val < 112) := by
      decide +kernel
    exact each ⟨n, fit⟩
  change decodedEvents seedSkipCode s = guardEvents s.pc s.sp (decide (n < 112))
  by_cases short : n < 112 <;>
    simp (config := {decide := true}) [seedSkipCode, decodedEvents, guardEvents, instructionObservation, dataAccesses,
      Arm64.execInstWithSvc, Arm64.execLogicalImm, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalLogical,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      count, masked, branch, short, BitVec.add_assoc]

set_option maxRecDepth 8192 in
private theorem optionalGuard_trace {base : Word} {s t : Arm64.State} (count : Word)
    (a : s.readReg64 .x9 = count) (b : t.readReg64 .x9 = count)
    (pcS : s.pc = base + 80#64) (pcT : t.pc = base + 80#64)
    (textS : (seedFinalProgram base).CodeLoaded s.mem) (textT : (seedFinalProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (decidePadding s) ∧ LinkedReplay t es (decidePadding t) ∧ es.length = 3 := by
  have va := padBranch_effect s count a
  have vb := padBranch_effect t count b
  obtain ⟨_, p⟩ := fragment_replay shortCheck pcS textS (va.status.trans liveS)
  obtain ⟨_, q⟩ := fragment_replay shortCheck pcT textT (vb.status.trans liveT)
  have shape : decodedEvents seedSkipCode s = decodedEvents seedSkipCode t := by
    rw [guardObserved s count a, guardObserved t count b, pcS, pcT, sp]
  have obs := p.decoded_events.trans (shape.trans q.decoded_events.symm)
  have safe := localLinkedForms (checkStraightLine_permitted shortCheck)
  exact ⟨_, LinkedReplay.from p safe, obs.symm ▸ LinkedReplay.from q safe, p.event_count⟩

set_option maxRecDepth 8192 in
theorem callerPadding_trace {base : Word} (a b : Invocation base)
    (sp : a.view.sp = b.view.sp) (size : a.message.bytes.size = b.message.bytes.size)
    (textA : (seedFinalProgram (base + 384#64)).CodeLoaded (callerFinalizeStarted a.view a.message).mem)
    (textB : (seedFinalProgram (base + 384#64)).CodeLoaded (callerFinalizeStarted b.view b.message).mem) :
    ∃ es, LinkedReplay (callerFinalizeStarted a.view a.message) es a.padded ∧
      LinkedReplay (callerFinalizeStarted b.view b.message) es b.padded ∧ es.length ≤ 768 := by
  let count := BitVec.ofNat 64 a.message.bytes.size
  have same := congrArg (BitVec.ofNat 64) size
  have readyA := callerPadInput a
  have readyB : PadInput (callerFinalizeStarted b.view b.message) count := by
    rw [show count = _ from same]
    exact callerPadInput b
  have siteA := callerFinalizeSite a
  have siteB := callerFinalizeSite b
  have pcA : (callerFinalizeStarted a.view a.message).pc = base + 384#64 + 40#64 := by
    rw [BitVec.add_assoc]; exact siteA.pc
  have pcB : (callerFinalizeStarted b.view b.message).pc = base + 384#64 + 40#64 := by
    rw [BitVec.add_assoc]; exact siteB.pc
  have ctx := siteA.context.trans ((congrArg (fun p : Word => p - 304#64) sp).trans siteB.context.symm)
  have buf := siteA.buffer.trans ((congrArg (fun p : Word => p - 304#64 + 72#64) sp).trans siteB.buffer.symm)
  have stack := siteA.stack.trans ((congrArg (fun p : Word => p - 400#64) sp).trans siteB.stack.symm)
  obtain ⟨es, x, y⟩ := padBlock_tracePublic count readyA readyB pcA pcB textA textB siteA.live siteB.live stack ctx buf
  have forms := localLinkedForms (padTraceCode_local (count.toNat % 128))
  have convert : padBlock (callerFinalizeStarted b.view b.message) (count.toNat % 128) = b.padded := by
    change padBlock (callerFinalizeStarted b.view b.message) (count.toNat % 128) =
      padBlock (callerFinalizeStarted b.view b.message) ((BitVec.ofNat 64 b.message.bytes.size).toNat % 128)
    rw [show count = _ from same]
  refine ⟨es, LinkedReplay.from x forms, convert ▸ LinkedReplay.from y forms, ?_⟩
  have loop (n : Nat) : (paddingLoopCode n).length = n * 5 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [paddingLoopCode, List.length_append, ih]
      change n * 5 + 5 = (n + 1) * 5
      omega
  rw [x.event_count]
  simp only [padTraceCode, List.length_append, loop]
  have head : seedMarkerCode.length = 5 := rfl
  have tail : zeroTestCode.length = 2 := rfl
  omega

private theorem clearIndexView (s : Arm64.State) :
    (runDecoded clearIndex s).pc = s.pc + 4#64 ∧ (runDecoded clearIndex s).sp = s.sp ∧
    (runDecoded clearIndex s).status = s.status ∧
    (runDecoded clearIndex s).readReg64 .x21 = s.readReg64 .x21 := ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
private theorem clearAfter_trace {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 108#64) (pcT : t.pc = base + 108#64)
    (textS : (seedFinalProgram base).CodeLoaded s.mem) (textT : (seedFinalProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp)
    (buf : s.readReg64 .x21 = t.readReg64 .x21)
    (a : ∀ i : Fin 14, (runDecoded clearIndex s).mem.canWrite ((runDecoded clearIndex s).readReg64 .x21 +
      BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (b : ∀ i : Fin 14, (runDecoded clearIndex t).mem.canWrite ((runDecoded clearIndex t).readReg64 .x21 +
      BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ∃ es, LinkedReplay s es (clearPrefix (runDecoded clearIndex s) 14) ∧
      LinkedReplay t es (clearPrefix (runDecoded clearIndex t) 14) ∧ es.length ≤ 64 := by
  let u := runDecoded clearIndex s
  let v := runDecoded clearIndex t
  have va := clearIndexView s
  have vb := clearIndexView t
  have check := clear_decodes.2.1
  have awakeS := va.2.2.1.trans liveS
  have awakeT := vb.2.2.1.trans liveT
  obtain ⟨_, x⟩ := fragment_replay check pcS textS awakeS
  obtain ⟨_, y⟩ := fragment_replay check pcT textT awakeT
  have regs : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sp, by simp⟩
  have same := (replay_public x y regs (by intro impossible; contradiction) (by decide +kernel)).1
  have siteS : u.pc = base + 112#64 := by rw [show u.pc = _ from va.1, pcS, BitVec.add_assoc]; rfl
  have siteT : v.pc = base + 112#64 := by rw [show v.pc = _ from vb.1, pcT, BitVec.add_assoc]; rfl
  have forms := checkStraightLine_permitted check
  obtain ⟨_, p, q, count⟩ := clearPrefix_trace siteS siteT (x.keeps_code forms textS) (y.keeps_code forms textT)
    awakeS awakeT rfl rfl a b (va.2.1.trans (sp.trans vb.2.1.symm))
    (va.2.2.2.trans (buf.trans vb.2.2.2.symm)) 14 (by decide)
  exact ⟨_, (LinkedReplay.from x (localLinkedForms forms)).append p,
    (same.symm ▸ LinkedReplay.from y (localLinkedForms forms)).append q, by
    rw [List.length_append, x.event_count, count]
    decide +kernel⟩

set_option maxRecDepth 8192 in
private theorem extraCompressor_trace {base : Word} {s t : Arm64.State}
    (left right : Crypto.Reference.SHA512Block.Block)
    (a : LoopInputs [left] (prepared s)) (b : LoopInputs [right] (prepared t))
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (blockProgram base).CodeLoaded s.mem) (textT : (blockProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (publicView : BlockPublic s t) (link : s.readReg64 .lr = t.readReg64 .lr)
    (countS : s.readReg64 .x2 = 1#64) (countT : t.readReg64 .x2 = 1#64) :
    ∃ es, LinkedReplay s es (runCompressor 1 s) ∧ LinkedReplay t es (runCompressor 1 t) ∧ es.length ≤ 16004 := by
  have lengths : [left].length = [right].length := rfl
  obtain ⟨_, _, one, two, forms, budget⟩ := runCompressor_tracePublic [left] [right] lengths
    (by change 1 < 2^64; decide) a b pcS pcT textS textT liveS liveT publicView link countS countT
  exact ⟨_, LinkedReplay.from one (localLinkedForms forms), LinkedReplay.from two (localLinkedForms forms), budget⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem callerOptional_trace {base : Word} (a b : Invocation base)
    (sp : a.view.sp = b.view.sp) (size : a.message.bytes.size = b.message.bytes.size)
    (textA : (seedFinalProgram (base + 384#64)).CodeLoaded a.padded.mem)
    (textB : (seedFinalProgram (base + 384#64)).CodeLoaded b.padded.mem) :
    ∃ es, LinkedReplay a.padded es a.preparedLength ∧
      LinkedReplay b.padded es b.preparedLength ∧ es.length ≤ 16100 := by
  let count := BitVec.ofNat 64 a.message.bytes.size
  let n := count.toNat % 128
  let s := a.padded
  let t := b.padded
  let u := decidePadding s
  let v := decidePadding t
  have ar := callerPrepareLength a
  have br := callerPrepareLength b
  have amount : count = BitVec.ofNat 64 b.message.bytes.size := congrArg (BitVec.ofNat 64) size
  have amountB : (BitVec.ofNat 64 b.message.bytes.size).toNat % 128 = n := congrArg (fun w : Word => w.toNat % 128) amount.symm
  have pdA := padBlock_result _ _ (callerPadInput a)
  have pdB := padBlock_result _ _ (callerPadInput b)
  have placeA := callerFinalizeSite a
  have placeB := callerFinalizeSite b
  have siteA : s.pc = base + 384#64 + 80#64 := by
    rw [show s.pc = _ from pdA.pc, placeA.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have siteB : t.pc = base + 384#64 + 80#64 := by
    rw [show t.pc = _ from pdB.pc, placeB.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have countB : t.readReg64 .x9 = count := br.bytes.trans amount.symm
  have sameSP : s.sp = t.sp := pdA.stack.trans (placeA.stack.trans
    ((congrArg (fun p : Word => p - 400#64) sp).trans (placeB.stack.symm.trans pdB.stack.symm)))
  have liveS := pdA.status.trans placeA.live
  have liveT := pdB.status.trans placeB.live
  obtain ⟨_, frontA, frontB, frontCount⟩ := optionalGuard_trace count ar.bytes countB siteA siteB textA textB liveS liveT sameSP
  have leftForm : a.preparedLength = prepareLength s n := rfl
  have rightForm : b.preparedLength = prepareLength t n := by
    change prepareLength t ((BitVec.ofNat 64 b.message.bytes.size).toNat % 128) = prepareLength t n
    rw [amountB]
  rw [leftForm, rightForm, prepareLength, prepareLength]
  by_cases short : n < 112
  · rw [if_pos short, if_pos short]
    exact ⟨_, frontA, frontB, by omega⟩
  · rw [if_neg short, if_neg short]
    have long := Nat.le_of_not_gt short
    have longB : 112 ≤ (BitVec.ofNat 64 b.message.bytes.size).toNat % 128 := amountB.symm ▸ long
    have ga := padBranch_effect s count ar.bytes
    have gb := padBranch_effect t count countB
    have stack := ga.stack.trans (sameSP.trans gb.stack.symm)
    have siteU : u.pc = base + 384#64 + 92#64 := by
      rw [show u.pc = _ from ga.pc, if_neg short, siteA, BitVec.add_assoc]
      rfl
    have siteV : v.pc = base + 384#64 + 92#64 := by
      rw [show v.pc = _ from gb.pc, if_neg short, siteB, BitVec.add_assoc]
      rfl
    obtain ⟨_, callA, callB, callBound⟩ := extraCall_trace siteU siteV
      (frontA.keepsCode textA) (frontB.keepsCode textB) (ga.status.trans liveS) (gb.status.trans liveT) stack
    let x := enterExtraBlock s
    let y := enterExtraBlock t
    let blockA := firstPadBlock a.message.bytes.data
    let blockB := firstPadBlock b.message.bytes.data
    have va := extraCall_effect u
    have vb := extraCall_effect v
    have aPC : x.pc = base + 624#64 := by
      rw [show x.pc = _ from va.cursor, siteU, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have bPC : y.pc = base + 624#64 := by
      rw [show y.pc = _ from vb.cursor, siteV, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have context : s.readReg64 .x19 = t.readReg64 .x19 := pdA.context.trans (placeA.context.trans
      ((congrArg (fun p : Word => p - 304#64) sp).trans (placeB.context.symm.trans pdB.context.symm)))
    have buffer : s.readReg64 .x21 = t.readReg64 .x21 := pdA.buffer.trans (placeA.buffer.trans
      ((congrArg (fun p : Word => p - 304#64 + 72#64) sp).trans (placeB.buffer.symm.trans pdB.buffer.symm)))
    have shared : BlockPublic x y := ⟨aPC.trans bPC.symm, va.stack.trans (stack.trans vb.stack.symm),
      va.source.trans (ga.buffer.trans (buffer.trans (gb.buffer.symm.trans vb.source.symm))),
      va.hash.trans (ga.context.trans (context.trans (gb.context.symm.trans vb.hash.symm)))⟩
    have link := va.ret.trans ((congrArg (fun p : Word => p + 16#64) (siteU.trans siteV.symm)).trans vb.ret.symm)
    have rA : LoopInputs [blockA] (prepared x) := ar.prepared long
    have rB : LoopInputs [blockB] (prepared y) := br.prepared longB
    obtain ⟨_, nativeA, nativeB, countCore⟩ := extraCompressor_trace blockA blockB rA rB aPC bPC
      (callerExtraText a) (callerExtraText b) (linkedRunning callA) (linkedRunning callB) shared link
      (show x.readReg64 .x2 = _ from va.count) (show y.readReg64 .x2 = _ from vb.count)
    have coreA := (frontA.append callA).append nativeA
    have coreB := (frontB.append callB).append nativeB
    have ra := runCompressor_result [blockA] x rA (show x.readReg64 .x2 = _ from va.count)
    have rb := runCompressor_result [blockB] y rB (show y.readReg64 .x2 = _ from vb.count)
    have afterA : (returnExtraBlock s).pc = base + 384#64 + 108#64 := by
      rw [show (returnExtraBlock s).pc = _ from ra.cursor, show x.readReg64 .lr = _ from va.ret, siteU, BitVec.add_assoc]
      rfl
    have afterB : (returnExtraBlock t).pc = base + 384#64 + 108#64 := by
      rw [show (returnExtraBlock t).pc = _ from rb.cursor, show y.readReg64 .lr = _ from vb.ret, siteV, BitVec.add_assoc]
      rfl
    have same := (ra.registers.regs 21 (by decide)).trans
      (va.buffer.trans (ga.buffer.trans (buffer.trans
        (gb.buffer.symm.trans (vb.buffer.symm.trans (rb.registers.regs 21 (by decide)).symm)))))
    obtain ⟨_, clearA, clearB, clearBound⟩ := clearAfter_trace afterA afterB
      (coreA.keepsCode textA) (coreB.keepsCode textB) (linkedRunning coreA) (linkedRunning coreB)
      (ra.stack.trans (shared.stack.trans rb.stack.symm)) same (ar.grant long) (br.grant longB)
    exact ⟨_, coreA.append clearA, coreB.append clearB, by
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      omega⟩

end Crypto.SHA512OneShot.ARM64
