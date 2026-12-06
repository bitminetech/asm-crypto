import Proofs.Ed25519PublicKey.ARM64PointCoreTrace
import Proofs.Ed25519PublicKey.ARM64MulRoundTailTrace
import Proofs.Ed25519PublicKey.ARM64MulScalarPointer
import Proofs.Ed25519PublicKey.ARM64MulOperandBinding

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.Reference.SHA512Block (Word)

private theorem prepareMulCall {base : Word} {s : Arm64.State}
    {off : Nat} {code : List Arm64.Instr} {disp : Word}
    (checked : checkStraightLine pointMulProgram off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (pointMulProgram base).CodeLoaded s.mem)
    (running : (runDecoded code s).status = .Running)
    (branch : BranchPath pointMulProgram base (runDecoded code s) disp) :
    LinkedReplay s (decodedEvents code s ++ [instructionObservation (.bl disp) (runDecoded code s)])
      (linkedBranch (runDecoded code s) disp) := by
  obtain ⟨_, actual⟩ := fragment_replay checked pc loaded running
  have accepted := checkStraightLine_permitted checked
  have valid : code.all linkedInstruction = true := by
    apply List.all_eq_true.mpr
    intro i h
    simp [linkedInstruction, List.all_eq_true.mp accepted i h]
  have direct : ([Arm64.Instr.bl disp] : List Arm64.Instr).all linkedInstruction = true := by
    simp [linkedInstruction, linkedControl]
  rw [← actual.decoded_events]
  exact (LinkedReplay.from actual valid).append (LinkedReplay.from branch direct)

private theorem doubleCallEvents_public {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents mulDoubleArgs s ++ [instructionObservation (.bl (1008#64 - 216#64)) (runDecoded mulDoubleArgs s)] =
      decodedEvents mulDoubleArgs t ++ [instructionObservation (.bl (1008#64 - 216#64)) (runDecoded mulDoubleArgs t)] := by
  let d : Word := 1008#64 - 216#64
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64 + 4#64, s.pc + 4#64 + 4#64 + d, s.sp, s.sp, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩,
     ⟨t.pc + 4#64, t.pc + 4#64 + 4#64, t.sp, t.sp, []⟩,
     ⟨t.pc + 4#64 + 4#64, t.pc + 4#64 + 4#64 + d, t.sp, t.sp, []⟩]
  rw [pc, sp]

private theorem addCallEvents_public {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents mulAddArgs s ++ [instructionObservation (.bl (448#64 - 232#64)) (runDecoded mulAddArgs s)] =
      decodedEvents mulAddArgs t ++ [instructionObservation (.bl (448#64 - 232#64)) (runDecoded mulAddArgs t)] := by
  let d : Word := 448#64 - 232#64
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64 + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64 + d, s.sp, s.sp, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩,
     ⟨t.pc + 4#64, t.pc + 4#64 + 4#64, t.sp, t.sp, []⟩,
     ⟨t.pc + 4#64 + 4#64, t.pc + 4#64 + 4#64 + 4#64, t.sp, t.sp, []⟩,
     ⟨t.pc + 4#64 + 4#64 + 4#64, t.pc + 4#64 + 4#64 + 4#64 + d, t.sp, t.sp, []⟩]
  rw [pc, sp]

private theorem doubleInvocation {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s) :
    PointPublicInvocation .doubling (base + 1008#64) (mulDoubleEntry s) := by
  have branch := linkedBranch_effect (mulDoubleSite s) (1008#64 - 216#64)
  have pc : (mulDoubleEntry s).pc = base + 1008#64 := by
    rw [show (mulDoubleEntry s).pc = _ from branch.target, place.doublePC, BitVec.add_assoc]
    rfl
  have args := mulDoubleEntry_geometry s
  have dst : (mulDoubleEntry s).readReg64 .x0 = (mulDoubleEntry s).sp + parentResultOffset .doubling := by
    rw [args.1, args.2, parentResultOffset, BitVec.add_zero]
  exact ⟨pc, place.doubleText, place.double, ⟨data.doubleFrame, data.doubleCopy, nofun⟩, data.doubleReturn, dst⟩

private theorem addInvocation {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s) :
    PointPublicInvocation .addition (base + 448#64) (mulAddEntry s) := by
  have branch := linkedBranch_effect (mulAddSite s) (448#64 - 232#64)
  have pc : (mulAddEntry s).pc = base + 448#64 := by
    rw [show (mulAddEntry s).pc = _ from branch.target, place.addPC, BitVec.add_assoc]
    rfl
  have args := mulAddEntry_geometry s
  have dst : (mulAddEntry s).readReg64 .x0 = (mulAddEntry s).sp + parentResultOffset .addition := by
    rw [args.1, args.2]
    rfl
  exact ⟨pc, place.addText, place.add, ⟨data.addFrame, data.addCopyLeft, fun _ => data.addCopyRight⟩, data.addReturn, dst⟩

private theorem doubleLink_same {base s t} (a : MulRoundPlacement base s) (b : MulRoundPlacement base t) :
    (mulDoubleEntry s).readReg64 .lr = (mulDoubleEntry t).readReg64 .lr :=
  (linkedBranch_effect (mulDoubleSite s) _).link.trans
    ((congrArg (· + 4#64) (a.doublePC.trans b.doublePC.symm)).trans (linkedBranch_effect (mulDoubleSite t) _).link.symm)

private theorem addLink_same {base s t} (a : MulRoundPlacement base s) (b : MulRoundPlacement base t) :
    (mulAddEntry s).readReg64 .lr = (mulAddEntry t).readReg64 .lr :=
  (linkedBranch_effect (mulAddSite s) _).link.trans
    ((congrArg (· + 4#64) (a.addPC.trans b.addPC.symm)).trans (linkedBranch_effect (mulAddSite t) _).link.symm)

private theorem doublePrefix {base s} (place : MulRoundPlacement base s) :
    LinkedReplay s (decodedEvents mulDoubleArgs s ++ [instructionObservation (.bl (1008#64 - 216#64)) (mulDoubleSite s)])
      (mulDoubleEntry s) :=
  prepareMulCall pointMul_decodes.2.2.2.2.2.1 place.entry place.text place.doubleLive
    (mulRound_replays base s place).linkDouble

private theorem addPrefix {base s} (place : MulRoundPlacement base s) :
    LinkedReplay (mulDoubled s) (decodedEvents mulAddArgs (mulDoubled s) ++
      [instructionObservation (.bl (448#64 - 232#64)) (mulAddSite s)]) (mulAddEntry s) :=
  prepareMulCall pointMul_decodes.2.2.2.2.2.2.2.1 place.afterDoublePC place.afterDoubleText place.addLive
    (mulRound_replays base s place).linkAdd

attribute [local irreducible] mulRound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulRound_linkedTracePublic_count {base s t} (a : MulRoundPlacement base s) (b : MulRoundPlacement base t)
    (ra : MulRoundResources s) (rb : MulRoundResources t) (i : Fin 256)
    (sp : s.sp = t.sp) (scalar : s.readReg64 .x20 = t.readReg64 .x20)
    (ca : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (cb : t.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    ∃ events, LinkedReplay s events (mulRound s) ∧ LinkedReplay t events (mulRound t) ∧ events.length ≤ 262960 := by
  have doubleSP := (mulDoubleEntry_geometry s).2.trans (sp.trans (mulDoubleEntry_geometry t).2.symm)
  have doublePtr := (doubleOperand s).trans (sp.trans (doubleOperand t).symm)
  obtain ⟨first, as', bs', firstCount⟩ := pointCore_linkedTracePublic_count (doubleInvocation a ra) (doubleInvocation b rb)
    doubleSP doublePtr nofun (doubleLink_same a b)
  have afterDoubled := (mulCallee_stacks a ra).1.trans (sp.trans (mulCallee_stacks b rb).1.symm)
  have addSP := (mulAddEntry_geometry s).2.trans (afterDoubled.trans (mulAddEntry_geometry t).2.symm)
  have readA := addOperands (mulDoubled s)
  have readB := addOperands (mulDoubled t)
  have addPtr := readA.1.trans (afterDoubled.trans readB.1.symm)
  have otherPtr := readA.2.trans ((congrArg (· + 256#64) afterDoubled).trans readB.2.symm)
  obtain ⟨middle, am, bm, middleCount⟩ := pointCore_linkedTracePublic_count (addInvocation a ra) (addInvocation b rb)
    addSP addPtr (fun _ => otherPtr) (addLink_same a b)
  have addedSP := (mulCallee_stacks a ra).2.trans (afterDoubled.trans (mulCallee_stacks b rb).2.symm)
  have countA := (mulAdded_keepsCounter a ra).trans ca
  have countB := (mulAdded_keepsCounter b rb).trans cb
  have sameScalar := (mulAdded_keepsScalar a ra).trans (scalar.trans (mulAdded_keepsScalar b rb).symm)
  have sameAddr : scalarAddress (mulAdded s) = scalarAddress (mulAdded t) := by
    unfold scalarAddress
    rw [sameScalar, countA, countB]
  obtain ⟨after, af, bf, afterCount⟩ := mulTail_linkedTracePublic_count a b i countA countB addedSP sameAddr
  have start := doubleCallEvents_public (a.entry.trans b.entry.symm) sp
  have apart := addCallEvents_public (a.afterDoublePC.trans b.afterDoublePC.symm) afterDoubled
  have callA := doublePrefix a
  have callB := doublePrefix b
  have moreA := addPrefix a
  have moreB := addPrefix b
  refine ⟨_, ((((callA.append as').append moreA).append am).append af),
    (((((start.symm ▸ callB).append bs').append (apart.symm ▸ moreB)).append bm).append bf), ?_⟩
  have args : mulDoubleArgs.length + mulAddArgs.length + 2 ≤ 32 := by decide +kernel
  simp only [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length, List.length_cons, List.length_nil]
  omega

set_option maxRecDepth 8192 in
theorem mulRound_linkedTracePublic {base s t} (a : MulRoundPlacement base s) (b : MulRoundPlacement base t)
    (ra : MulRoundResources s) (rb : MulRoundResources t) (i : Fin 256)
    (sp : s.sp = t.sp) (scalar : s.readReg64 .x20 = t.readReg64 .x20)
    (ca : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (cb : t.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    ∃ events, LinkedReplay s events (mulRound s) ∧ LinkedReplay t events (mulRound t) := by
  obtain ⟨events, ps, pt, _⟩ := mulRound_linkedTracePublic_count a b ra rb i sp scalar ca cb
  exact ⟨events, ps, pt⟩

end Crypto.Ed25519.PublicKey.ARM64
