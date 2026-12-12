import Proofs.Ed25519Hash.ARM64FinalAdmission

namespace Crypto.Ed25519.Hash.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_read caller_region_contains_offset instructionObservation dataAccesses addWithCarry64_add)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint stackRegion stackRegion_valid)
open Crypto.SHA512Final.ARM64 (scope stateRegion digestRegion OutputEntry TailLoaded ChainLoaded PublicAgreement public_trace)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI)
open Crypto.SHA512Update.ARM64 (StateMatches)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Final (finalize)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay linkedInstruction)
open Crypto.Poly1305.ARM64 (fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

private theorem restoreGrants {profile base} (c : ClosingCall profile base) (s : State)
    {events} (r : LinkedReplay c.cpu events s) (sp : s.sp = c.cpu.sp - 336#64) : ReturnGrants s := by
  let frame := openingFrame c.cpu
  have valid : frame.Valid := stackRegion_valid _ _ c.opening.space
  have word (off : Nat) (fit : off + 8 ≤ 1088) : s.mem.canRead (frame.base + BitVec.ofNat 64 off) 8 = true :=
    caller_region_read _ _ valid (fun p hit => r.keepsReadable p 1 (c.frameRead p hit)) off 8 fit
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sp, show c.cpu.sp - 336#64 + 304#64 = c.cpu.sp - 32#64 by bv_omega]
    exact Crypto.Ed25519.PublicKey.ARM64.subAligned c.cpu.sp 32 (by have := c.opening.space; omega)
      (by decide) c.opening.aligned
  all_goals
    rw [sp]
    first
    | rw [show c.cpu.sp - 336#64 + 304#64 = frame.base + BitVec.ofNat 64 1056 by
        change c.cpu.sp - 336#64 + 304#64 = c.cpu.sp - 1088#64 + 1056#64; bv_omega]
      exact word 1056 (by decide)
    | rw [show c.cpu.sp - 336#64 + 312#64 = frame.base + BitVec.ofNat 64 1064 by
        change c.cpu.sp - 336#64 + 312#64 = c.cpu.sp - 1088#64 + 1064#64; bv_omega]
      exact word 1064 (by decide)
    | rw [show c.cpu.sp - 336#64 + 320#64 = frame.base + BitVec.ofNat 64 1072 by
        change c.cpu.sp - 336#64 + 320#64 = c.cpu.sp - 1088#64 + 1072#64; bv_omega]
      exact word 1072 (by decide)
    | rw [show c.cpu.sp - 336#64 + 328#64 = frame.base + BitVec.ofNat 64 1080 by
        change c.cpu.sp - 336#64 + 328#64 = c.cpu.sp - 1088#64 + 1080#64; bv_omega]
      exact word 1080 (by decide)

def savedWord (s : State) (i : Nat) :=
  if i = 0 then s.readReg64 .x29 else if i = 1 then s.readReg64 .x30
  else if i = 2 then s.readReg64 .x19 else s.readReg64 .x20

private theorem savedWords_memory (s : State) :
    savedMemory s = Crypto.HMACSHA256.ARM64.writeWords s.mem (s.sp - 32#64) (savedWord s) 4 := by
  simp (config := {decide := true}) [savedMemory, Crypto.HMACSHA256.ARM64.writeWords, savedWord]

structure Finished {profile : LinkProfile} {base : Word} (c : ClosingCall profile base)
    (out : State) (events : List InstructionObservation) : Prop where
  replay : LinkedReplay c.cpu events out
  work : events.length ≤ 18000 * c.message.bytes.size + 1221171
  stack : out.sp = c.cpu.sp
  returns : out.pc = c.cpu.readReg64 .lr
  fp : out.readReg64 .x29 = c.cpu.readReg64 .x29
  link : out.readReg64 .lr = c.cpu.readReg64 .lr
  x19 : out.readReg64 .x19 = c.cpu.readReg64 .x19
  x20 : out.readReg64 .x20 = c.cpu.readReg64 .x20
  unspilled : Unspilled c.cpu out
  x18 : out.readReg64 .x18 = c.cpu.readReg64 .x18
  running : out.status = .Running
  status : out.readReg64 .x0 = 0#64
  digest : ∀ i : Fin 64, out.mem.read8 (c.cpu.readReg64 .x3 + BitVec.ofNat 64 i.val) =
    ((Crypto.Reference.Ed25519HashRFC.reference c.prefixBytes c.message.bytes).2.get i).toBitVec
  outside : ∀ p, ¬(openingFrame c.cpu).Contains p → ¬(⟨c.cpu.readReg64 .x3, 64⟩ : Region).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

attribute [local irreducible] finalize Crypto.Reference.Ed25519HashRFC.reference

set_option maxRecDepth 14000 in
set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency true in
private theorem digestOfInput {profile : LinkProfile} {base : Word} (c : StreamingCall profile base) :
    (finalize c.fullInput).2.2 = (Crypto.Reference.Ed25519HashRFC.reference c.prefixBytes c.message.bytes).2 := by
  have short : c.prefixBytes.data.size < 128 := by
    change c.prefixBytes.size < 128
    rcases c.prefixSize with h | h <;> omega
  let after := (Crypto.Reference.SHA512Update.update initial c.prefixBytes.data c.prefixFits).2
  have nextFit : after.count.toNat + c.message.bytes.data.size < 2 ^ 64 := c.messageFits
  change (finalize (Crypto.Reference.SHA512Update.update after c.message.bytes.data nextFit).2).2.2 = _
  have pair : (0, (finalize c.fullInput).2.2) =
      Crypto.Reference.Ed25519HashRFC.reference c.prefixBytes c.message.bytes :=
    streaming_agrees c.prefixBytes.data c.message.bytes.data short c.prefixFits nextFit
  exact (congrArg (Prod.snd : Nat × Vector UInt8 64 → Vector UInt8 64) pair)

structure FinalReturned {profile : LinkProfile} {base : Word} (c : ClosingCall profile base)
    (out : State) (events : List InstructionObservation) : Prop where
  replay : LinkedReplay c.cpu events out
  work : events.length ≤ 18000 * c.message.bytes.size + 1221167
  pc : out.pc = base + 108#64
  stack : out.sp = c.cpu.sp - 336#64
  running : out.status = .Running
  status : out.readReg64 .x0 = 0#64
  digest : ∀ i : Fin 64, out.mem.read8 (c.cpu.readReg64 .x3 + BitVec.ofNat 64 i.val) =
    ((Crypto.Reference.Ed25519HashRFC.reference c.prefixBytes c.message.bytes).2.get i).toBitVec
  outside : ∀ p, ¬(openingFrame c.cpu).Contains p → ¬(⟨c.cpu.readReg64 .x3, 64⟩ : Region).Contains p →
    out.mem.cells p = c.cpu.mem.cells p
  unspilled : Unspilled c.cpu out
  x18 : out.readReg64 .x18 = c.cpu.readReg64 .x18
  saved : ∀ p, (savedExtent c.cpu).Contains p → out.mem.cells p = (savedMemory c.cpu).cells p

attribute [local irreducible] HashCall.enter

abbrev finalTarget (profile : LinkProfile) (s : State) := HashCall.final.enter profile s
noncomputable abbrev viewedTarget (profile : LinkProfile) (base : Word) (s : State) := finalView (shaBase profile base) (finalTarget profile s)

structure FinalReady {profile base} (c : ClosingCall profile base) (input : State) : Prop where
  entry : OutputEntry (shaBase profile base) (viewedTarget profile base input) c.fullInput
  tail : TailLoaded (viewedTarget profile base input) c.fullInput
  chain : ChainLoaded (viewedTarget profile base input) c.fullInput
  stack : (finalTarget profile input).sp = c.cpu.sp - 336#64
  context : (finalTarget profile input).readReg64 .x0 = (finalTarget profile input).sp
  output : (finalTarget profile input).readReg64 .x1 = c.cpu.readReg64 .x3
  memory : (finalTarget profile input).mem = input.mem
  link : (finalTarget profile input).readReg64 .lr = base + 104#64 + 4#64

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem prepareFinal {profile base} (c : ClosingCall profile base) {input stream}
    (prior : Streamed c.toStreamingCall input stream) :
    ∃ events, LinkedReplay input events (finalTarget profile input) ∧ events.length = 3 ∧ FinalReady c input := by
  obtain ⟨handoff, call, finalPC, finalSP, finalMem, finalLive, finalLR, finalContext, finalDigest, callCost⟩ :=
    HashCall.final.handoff profile base input prior.pc (prior.path.keepsCode c.code) prior.live
  let child := HashCall.final.enter profile input
  let sha := shaBase profile base
  let view := finalView sha child
  have childSP : child.sp = c.cpu.sp - 336#64 := finalSP.trans prior.stack
  have childCtx : child.readReg64 .x0 = child.sp := finalContext.trans finalSP.symm
  have dest : child.readReg64 .x1 = c.cpu.readReg64 .x3 := finalDigest.trans prior.digest
  have streamCall := prior.path.append call
  have before : StateMatches child.mem child.sp c.toStreamingCall.fullInput := by
    rw [finalMem, finalSP]
    exact prior.value
  have image := c.update.advance streamCall (fun p hit =>
    (congrArg (fun m : Arm64.Memory => m.cells p) finalMem).trans
      (prior.outside p (fun stk => c.initLink.separate p ⟨stk, hit⟩)))
  obtain ⟨entry, tail, chain⟩ := admitFinal c child streamCall finalPC finalLive childSP childCtx dest before image
  exact ⟨handoff, call, callCost, entry, tail, chain, childSP, childCtx, dest, finalMem, finalLR⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency true in
theorem completeFinal {profile base} (c : ClosingCall profile base) {input stream}
    (prior : Streamed c.toStreamingCall input stream) (ready : FinalReady c input)
    {handoff finalized returned}
    (call : LinkedReplay input handoff (finalTarget profile input)) (callLength : handoff.length = 3)
    (body : LinkedReplay (finalTarget profile input) finalized returned) (finalBound : finalized.length ≤ 33100)
    (abi : OrdinaryABI (finalTarget profile input) returned)
    (digest : ∀ i : Fin 64, returned.mem.read8 (((finalTarget profile input).readReg64 .x1) +
      BitVec.ofNat 64 i.val) = ((finalize c.fullInput).2.2.get i).toBitVec)
    (frame : ∀ p, ¬(scope (shaBase profile base) (viewedTarget profile base input)).exclusive p →
      returned.mem.cells p = (finalTarget profile input).mem.cells p)
    (x18 : returned.readReg64 .x18 = (finalTarget profile input).readReg64 .x18) :
    FinalReturned c returned ((stream ++ handoff) ++ finalized) := by
  let child := finalTarget profile input
  let sha := shaBase profile base
  let view := viewedTarget profile base input
  have childSP := ready.stack
  have childCtx := ready.context
  have dest : child.readReg64 .x1 = c.cpu.readReg64 .x3 := ready.output
  have finalMem := ready.memory
  have returnedSP := abi.stack.trans childSP
  have returnedPC : returned.pc = base + 108#64 := by
    rw [abi.returnPC, ready.link, BitVec.add_assoc]
    rfl
  refine ⟨(prior.path.append call).append body, ?_, returnedPC,
    returnedSP, abi.live, abi.status, ?_, ?_, ?_,
    x18.trans ((handoff_x18 .final profile input).trans prior.x18), ?_⟩
  · simp only [List.length_append, callLength]
    have := prior.bound
    omega
  · intro i
    have byteAt : returned.mem.read8 (child.readReg64 .x1 + BitVec.ofNat 64 i.val) =
        ((finalize c.fullInput).2.2.get i).toBitVec := digest i
    simpa only [dest, digestOfInput c.toStreamingCall] using byteAt
  · have valid := stackRegion_valid c.cpu.sp 1088 c.opening.space
    have contextRegion : stateRegion view = regionSlice (openingFrame c.cpu) 752 200 := by
      change (⟨child.readReg64 .x0, 200⟩ : Region) = _
      rw [childCtx, childSP]
      exact (Crypto.HMACSHA256.stackRegion_slice c.cpu.sp 1088 752 200 (by decide)).symm
    have scratchRegion : finalFrame view = regionSlice (openingFrame c.cpu) 16 736 := by
      change (⟨child.sp - 736#64, 736⟩ : Region) = _
      rw [childSP, BitVec.sub_sub]
      exact (Crypto.HMACSHA256.stackRegion_slice c.cpu.sp 1088 16 736 (by decide)).symm
    intro p stackOutside destOutside
    have away : ¬(scope sha view).exclusive p := by
      rintro (ctx | out | scratch)
      · exact stackOutside (regionSlice_inside _ _ _ valid (by decide : 752 + 200 ≤ 1088) p (contextRegion ▸ ctx))
      · apply destOutside
        change (⟨child.readReg64 .x1, 64⟩ : Region).Contains p at out
        rwa [dest] at out
      · exact stackOutside (regionSlice_inside _ _ _ valid (by decide : 16 + 736 ≤ 1088) p (scratchRegion ▸ scratch))
    exact (frame p away).trans ((congrArg (fun m : Arm64.Memory => m.cells p) finalMem).trans (prior.outside p stackOutside))
  · exact (prior.unspilled.trans (handoff_unspilled .final profile input)).trans (fun i _ => abi.saved i)
  · intro p saved
    have valid := stackRegion_valid c.cpu.sp 1088 c.opening.space
    have inFrame := regionSlice_inside _ _ _ valid (by decide : 1056 + 32 ≤ 1088) p saved
    have away : ¬(scope sha view).exclusive p := by
      rintro (ctx | out | scratch)
      · have reg : stateRegion view = regionSlice (openingFrame c.cpu) 752 200 := by
          change (⟨child.readReg64 .x0, 200⟩ : Region) = _
          rw [childCtx, childSP]
          exact (Crypto.HMACSHA256.stackRegion_slice c.cpu.sp 1088 752 200 (by decide)).symm
        exact regionSlices_disjoint _ 752 200 1056 32 valid (by decide) (by decide : 1056 + 32 ≤ 1088)
          p ⟨reg ▸ ctx, saved⟩
      · change (⟨child.readReg64 .x1, 64⟩ : Region).Contains p at out
        rw [dest] at out
        exact c.digestFrame p ⟨out, inFrame⟩
      · have reg : finalFrame view = regionSlice (openingFrame c.cpu) 16 736 := by
          change (⟨child.sp - 736#64, 736⟩ : Region) = _
          rw [childSP, BitVec.sub_sub]
          exact (Crypto.HMACSHA256.stackRegion_slice c.cpu.sp 1088 16 736 (by decide)).symm
        exact regionSlices_disjoint _ 16 736 1056 32 valid (by decide) (by decide : 1056 + 32 ≤ 1088)
          p ⟨reg ▸ scratch, saved⟩
    exact (frame p away).trans ((congrArg (fun m : Arm64.Memory => m.cells p) finalMem).trans (prior.saved p saved))


theorem finalReturn {profile : LinkProfile} {base : Word} (c : ClosingCall profile base) :
    ∃ out events, FinalReturned c out events := by
  have pub : StreamPublic c.toStreamingCall c.toStreamingCall := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨input, _, stream, pre, _⟩ := streaming_matched c.toStreamingCall c.toStreamingCall pub
  obtain ⟨handoff, call, callCost, ready⟩ := prepareFinal c pre
  obtain ⟨returned, finalized, body, cost, abi, digest, frame, x18⟩ :=
    finalChild ready.entry ready.tail ready.chain (actual := finalTarget profile input) rfl (fun _ _ => rfl)
  exact ⟨returned, (stream ++ handoff) ++ finalized, completeFinal c pre ready call callCost body cost abi digest frame x18⟩

structure HashPublic {profile base} (a b : ClosingCall profile base) : Prop where
  stream : StreamPublic a.toStreamingCall b.toStreamingCall
  digest : a.cpu.readReg64 .x3 = b.cpu.readReg64 .x3
  link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

private theorem fullCount {profile base} (c : StreamingCall profile base) :
    c.fullInput.count.toNat = c.prefixBytes.size + c.message.bytes.size := by
  unfold StreamingCall.fullInput
  change (Crypto.Reference.SHA512Update.count c.prefixed c.message.bytes.data).toNat =
    c.prefixBytes.size + c.message.bytes.size
  rw [Crypto.Reference.SHA512Update.count_exact _ _ c.messageFits, c.prefixedCount]
  rfl

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1300000 in
theorem finalReturn_matched {profile base} (a b : ClosingCall profile base) (pub : HashPublic a b) :
    ∃ outA outB events, FinalReturned a outA events ∧ FinalReturned b outB events := by
  obtain ⟨left, right, stream, pa, pb⟩ := streaming_matched a.toStreamingCall b.toStreamingCall pub.stream
  obtain ⟨_, _, _, ra⟩ := prepareFinal a pa
  obtain ⟨_, _, _, rb⟩ := prepareFinal b pb
  have stack := ra.stack.trans ((congrArg (· - 336#64) pub.stream.stack).trans rb.stack.symm)
  have top := pa.stack.trans ((congrArg (· - 336#64) pub.stream.stack).trans pb.stack.symm)
  obtain ⟨handoff, callA, callB, cost⟩ := HashCall.final.handoff_matched profile base left right pa.pc pb.pc
    (pa.path.keepsCode a.code) (pb.path.keepsCode b.code) pa.live pb.live top
  have inCount : a.fullInput.count = b.fullInput.count := by
    apply BitVec.eq_of_toNat_eq
    rw [fullCount, fullCount, a.prefixWidth, b.prefixWidth, pub.stream.words, pub.stream.count]
  have fp : PublicAgreement (viewedTarget profile base left) (viewedTarget profile base right) a.fullInput b.fullInput :=
    ⟨inCount, stack, ra.context.trans (stack.trans rb.context.symm),
      ra.output.trans (pub.digest.trans rb.output.symm), ra.link.trans rb.link.symm⟩
  obtain ⟨events, sa, sb, bound⟩ := public_trace ra.entry rb.entry ra.tail rb.tail fp
  obtain ⟨outA, bodyA, abiA, digestA, frameA, x18A⟩ :=
    transferFinalChild ra.entry ra.tail ra.chain sa (actual := finalTarget profile left) rfl (fun _ _ => rfl)
  obtain ⟨outB, bodyB, abiB, digestB, frameB, x18B⟩ :=
    transferFinalChild rb.entry rb.tail rb.chain sb (actual := finalTarget profile right) rfl (fun _ _ => rfl)
  have callCost : handoff.length = 3 := cost
  exact ⟨outA, outB, (stream ++ handoff) ++ events, completeFinal a pa ra callA callCost bodyA bound abiA digestA frameA x18A,
    completeFinal b pb rb callB callCost bodyB bound abiB digestB frameB x18B⟩

private theorem returnedWord {profile base} {c : ClosingCall profile base} {returned events}
    (step : FinalReturned c returned events) (i : Fin 4) :
    returned.mem.read64 (c.cpu.sp - 32#64 + BitVec.ofNat 64 (8 * i.val)) = savedWord c.cpu i.val := by
  have extent : savedExtent c.cpu = ⟨c.cpu.sp - 32#64, 32⟩ :=
    Crypto.HMACSHA256.stackRegion_slice c.cpu.sp 1088 1056 32 (by decide)
  have savedValid : (savedExtent c.cpu).Valid := regionSlice_valid _ _ _
    (stackRegion_valid c.cpu.sp 1088 c.opening.space) (by decide : 1056 + 32 ≤ 1088)
  have keeps : returned.mem.read64 (c.cpu.sp - 32#64 + BitVec.ofNat 64 (8 * i.val)) =
      (savedMemory c.cpu).read64 (c.cpu.sp - 32#64 + BitVec.ofNat 64 (8 * i.val)) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    apply step.saved
    rw [extent, BitVec.add_assoc, ← BitVec.ofNat_add]
    have bounded : 8 * i.val + j.val < 32 := by have := i.isLt; have := j.isLt; omega
    exact caller_region_contains_offset ⟨c.cpu.sp - 32#64, 32⟩ (extent ▸ savedValid) _ bounded
  rw [keeps, savedWords_memory]
  exact Crypto.HMACSHA256.ARM64.writeWords_word c.cpu.mem (c.cpu.sp - 32#64) (savedWord c.cpu)
    4 i.val i.isLt (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
private theorem wrapperReturn_events (s : State) (grant : ReturnGrants s) :
    decodedEvents wrapperReturn s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp + 304#64, []⟩,
       ⟨s.pc + 4#64, s.pc + 8#64, s.sp + 304#64, s.sp + 304#64,
         [⟨false, s.sp + 320#64, 8⟩, ⟨false, s.sp + 328#64, 8⟩]⟩,
       ⟨s.pc + 8#64, s.pc + 12#64, s.sp + 304#64, s.sp + 336#64,
         [⟨false, s.sp + 304#64, 8⟩, ⟨false, s.sp + 312#64, 8⟩]⟩,
       ⟨s.pc + 12#64, s.mem.read64 (s.sp + 312#64), s.sp + 336#64, s.sp + 336#64, []⟩] := by
  have align := grant.aligned
  have h29 := grant.read29
  have h30 := grant.read30
  have h19 := grant.read19
  have h20 := grant.read20
  simp (config := {decide := true}) [wrapperReturn, decodedEvents, instructionObservation, dataAccesses,
    execInstWithSvc, execLdp, execAddSubImm, evalAddSub, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.spAligned, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.advancePC, State.setPC, RegFile.read, RegFile.write, Memory.readSized,
    addWithCarry64_add, align, h29, h30, h19, h20, BitVec.add_assoc]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 600000 in
theorem finishFromFinal {profile : LinkProfile} {base : Word} {c : ClosingCall profile base} {returned events}
    (step : FinalReturned c returned events) :
    Finished c (runDecoded wrapperReturn returned) (events ++ decodedEvents wrapperReturn returned) := by
  have ret := return_effect returned (restoreGrants c returned step.replay step.stack)
  have checked := (wrapper_decodes profile).2.2.2.2.2.2.2
  obtain ⟨restored, endPath⟩ := fragment_replay checked step.pc (step.replay.keepsCode c.code)
    (ret.2.1.trans step.running)
  have endForms : wrapperReturn.all linkedInstruction = true := by decide +kernel
  let result := runDecoded wrapperReturn returned
  have addr29 : returned.sp + 304#64 = c.cpu.sp - 32#64 + BitVec.ofNat 64 (8 * (0 : Fin 4).val) := by
    rw [step.stack]
    bv_omega
  have addr30 : returned.sp + 312#64 = c.cpu.sp - 32#64 + BitVec.ofNat 64 (8 * (1 : Fin 4).val) := by
    rw [step.stack]
    bv_omega
  have addr19 : returned.sp + 320#64 = c.cpu.sp - 32#64 + BitVec.ofNat 64 (8 * (2 : Fin 4).val) := by
    rw [step.stack]
    bv_omega
  have addr20 : returned.sp + 328#64 = c.cpu.sp - 32#64 + BitVec.ofNat 64 (8 * (3 : Fin 4).val) := by
    rw [step.stack]
    bv_omega
  have endCost : restored.length = 4 := endPath.event_count.trans rfl
  rw [← endPath.decoded_events]
  refine ⟨step.replay.append (LinkedReplay.from endPath endForms), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      step.unspilled.trans (return_unspilled returned), (wrapperReturn_x18 returned).trans step.x18,
      ret.2.1.trans step.running, ret.2.2.2.2.1.trans step.status, ?_, ?_⟩
  · rw [List.length_append, endCost]
    have := step.work
    omega
  · exact ret.2.2.1.trans (by rw [step.stack, BitVec.sub_add_cancel])
  · exact ret.1.trans ((congrArg returned.mem.read64 addr30).trans (returnedWord step 1))
  · exact ret.2.2.2.2.2.2.2.1.trans ((congrArg returned.mem.read64 addr29).trans (returnedWord step 0))
  · exact ret.2.2.2.2.2.2.2.2.trans ((congrArg returned.mem.read64 addr30).trans (returnedWord step 1))
  · exact ret.2.2.2.2.2.1.trans ((congrArg returned.mem.read64 addr19).trans (returnedWord step 2))
  · exact ret.2.2.2.2.2.2.1.trans ((congrArg returned.mem.read64 addr20).trans (returnedWord step 3))
  · intro i
    change result.mem.read8 _ = _
    rw [show result.mem = returned.mem from ret.2.2.2.1]
    exact step.digest i
  · intro p stackOutside destOutside
    rw [show result.mem = returned.mem from ret.2.2.2.1]
    exact step.outside p stackOutside destOutside

theorem finishHash {profile : LinkProfile} {base : Word} (c : ClosingCall profile base) :
    ∃ out events, Finished c out events := by
  obtain ⟨_, _, step⟩ := finalReturn c
  exact ⟨_, _, finishFromFinal step⟩

set_option maxRecDepth 12000 in
theorem finishHash_matched {profile base} (a b : ClosingCall profile base) (pub : HashPublic a b) :
    ∃ outA outB events, Finished a outA events ∧ Finished b outB events := by
  obtain ⟨left, right, events, x, y⟩ := finalReturn_matched a b pub
  have sameStack := x.stack.trans ((congrArg (· - 336#64) pub.stream.stack).trans y.stack.symm)
  have link {c : ClosingCall profile base} {out events} (f : FinalReturned c out events) :
      out.mem.read64 (out.sp + 312#64) = c.cpu.readReg64 .lr := by
    have addr : out.sp + 312#64 = c.cpu.sp - 32#64 + BitVec.ofNat 64 (8 * (1 : Fin 4).val) := by
      rw [f.stack]
      bv_omega
    rw [addr]
    exact returnedWord f 1
  have same : decodedEvents wrapperReturn left = decodedEvents wrapperReturn right := by
    rw [wrapperReturn_events _ (restoreGrants a left x.replay x.stack),
      wrapperReturn_events _ (restoreGrants b right y.replay y.stack),
      x.pc, y.pc, link x, link y, pub.link, sameStack]
  exact ⟨_, _, _, finishFromFinal x,
    (congrArg (events ++ ·) same).symm ▸ finishFromFinal y⟩

end Crypto.Ed25519.Hash.ARM64
