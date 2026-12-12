import Proofs.Ed25519Hash.ARM64Opening
import Proofs.HMACSHA256.ARM64Ranges

namespace Crypto.Ed25519.Hash.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded
  addWithCarry64_add addWithCarry64_sub)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Blocks.ARM64.Caller (linkLocal)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem wrapperEnter_events (s : State) (g : EnterGrants s) :
    decodedEvents wrapperEnter s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp - 32#64, [⟨true, s.sp - 32#64, 8⟩, ⟨true, s.sp - 32#64 + 8#64, 8⟩]⟩,
       ⟨s.pc + 4#64, s.pc + 8#64, s.sp - 32#64, s.sp - 32#64, []⟩,
       ⟨s.pc + 8#64, s.pc + 12#64, s.sp - 32#64, s.sp - 32#64,
        [⟨true, s.sp - 32#64 + 16#64, 8⟩, ⟨true, s.sp - 32#64 + 24#64, 8⟩]⟩,
       ⟨s.pc + 12#64, s.pc + 16#64, s.sp - 32#64, s.sp - 336#64, []⟩] := by
  have align := g.aligned
  unfold State.spAligned at align
  have frame := g.frameAligned
  have h29 := g.write29
  have h30 := g.write30
  have h19 := g.write19
  have h20 := g.write20
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc] at frame h29 h30 h19 h20
  have sub := addWithCarry64_sub (s.sp + 18446744073709551584#64) 304#64
  change (AddWithCarry64 (s.sp + 18446744073709551584#64) 18446744073709551311#64 true).1 = _ at sub
  simp (config := {decide := true}) [wrapperEnter, decodedEvents, instructionObservation, dataAccesses,
    execInstWithSvc, execStp, execAddSubImm, evalAddSub, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.spAligned, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, State.setMem, RegFile.read, RegFile.write, Memory.writeSized,
    addWithCarry64_add, align, frame, h29, h30, h19, h20, BitVec.add_assoc, BitVec.sub_eq_add_neg, sub]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem wrapperHeader_events (s : State) (g : HeaderGrants s) :
    decodedEvents wrapperHeader s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 8#64, s.pc + 12#64, s.sp, s.sp, [⟨false, s.readReg64 .x1, 8⟩]⟩,
       ⟨s.pc + 12#64, s.pc + 16#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 16#64, s.pc + 20#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 20#64, s.pc + 24#64, s.sp, s.sp,
         [⟨true, s.sp + 208#64, 8⟩, ⟨true, s.sp + 216#64, 8⟩]⟩,
       ⟨s.pc + 24#64, s.pc + 28#64, s.sp, s.sp, [⟨true, s.sp + 224#64, 8⟩]⟩,
       ⟨s.pc + 28#64, s.pc + 32#64, s.sp, s.sp, []⟩] := by
  have aligned := g.aligned
  unfold State.spAligned at aligned
  have count := g.count
  change s.mem.canRead (s.regs.regs 1#5) 8 = true at count
  have size := g.size
  have offset := g.offset
  have length := g.length
  simp (config := {decide := true}) [wrapperHeader, decodedEvents, instructionObservation, dataAccesses,
    execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64, execMoveWide, execLdr, execStp, execStr,
    evalAddrMode, State.spAligned, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg,
    State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setMem, RegFile.read,
    RegFile.write, Memory.writeSized, Memory.readSized, execAddSubImm, evalAddSub, addWithCarry64_add,
    aligned, count, size, offset, length, BitVec.add_assoc]


private theorem untilCopy {profile base s words} (g : OpeningGrants s words) (pc : s.pc = base)
    (loaded : (linkedProgram profile base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedReplay s (decodedEvents wrapperEnter s ++ decodedEvents wrapperHeader (entered s)) (described s) ∧
      (described s).pc = base + 48#64 ∧ (described s).status = .Running := by
  have a := enter_effect s g.enter
  have b := header_effect (entered s) g.header
  have pcA : (entered s).pc = base + 16#64 := a.1.trans (by rw [pc])
  have pcB : (described s).pc = base + 48#64 := by
    change (runDecoded wrapperHeader (entered s)).pc = _
    rw [b.1, pcA, BitVec.add_assoc]
    rfl
  have liveA := a.2.1.trans live
  have liveB := b.2.1.trans liveA
  obtain ⟨_, x⟩ := fragment_replay (wrapper_decodes profile).1 (by simpa using pc) loaded liveA
  have codeA := x.keeps_code (checkStraightLine_permitted (wrapper_decodes profile).1) loaded
  obtain ⟨_, y⟩ := fragment_replay (wrapper_decodes profile).2.1 pcA codeA liveB
  exact ⟨(x.decoded_events ▸ LinkedReplay.from x (linkLocal (checkStraightLine_permitted (wrapper_decodes profile).1))).append
    (y.decoded_events ▸ LinkedReplay.from y (linkLocal (checkStraightLine_permitted (wrapper_decodes profile).2.1))), pcB, liveB⟩

set_option maxRecDepth 12000 in
theorem opening_matched {profile base s t words} (gs : OpeningGrants s words) (gt : OpeningGrants t words)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (codeS : (linkedProgram profile base).CodeLoaded s.mem) (codeT : (linkedProgram profile base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (stack : s.sp = t.sp) (prefixPtr : s.readReg64 .x0 = t.readReg64 .x0)
    (length : s.readReg64 .x1 = t.readReg64 .x1) :
    ∃ events, LinkedReplay s events (initEntry profile s words) ∧
      LinkedReplay t events (initEntry profile t words) ∧ events.length = 14 + 4 * words := by
  obtain ⟨fs, ps, ls⟩ := untilCopy gs pcS codeS liveS
  obtain ⟨ft, pt, lt⟩ := untilCopy gt pcT codeT liveT
  have entryS := enter_effect s gs.enter
  have at' := enter_effect t gt.enter
  have bs := header_effect (entered s) gs.header
  have bt := header_effect (entered t) gt.header
  have enteredPC : (entered s).pc = (entered t).pc :=
    entryS.1.trans ((congrArg (· + 16#64) (pcS.trans pcT.symm)).trans at'.1.symm)
  have enteredSP : (entered s).sp = (entered t).sp :=
    entryS.2.2.1.trans ((congrArg (· - 336#64) stack).trans at'.2.2.1.symm)
  have field1 : (entered s).readReg64 .x1 = (entered t).readReg64 .x1 :=
    entryS.2.2.2.2.2.1.trans (length.trans at'.2.2.2.2.2.1.symm)
  have front : decodedEvents wrapperEnter s ++ decodedEvents wrapperHeader (entered s) =
      decodedEvents wrapperEnter t ++ decodedEvents wrapperHeader (entered t) := by
    rw [wrapperEnter_events _ gs.enter, wrapperEnter_events _ gt.enter, pcS, pcT, stack,
      wrapperHeader_events _ gs.header, wrapperHeader_events _ gt.header, enteredPC, enteredSP, field1]
  have descriptorSP : (described s).sp = (described t).sp :=
    bs.2.2.1.trans (enteredSP.trans bt.2.2.1.symm)
  have src : (described s).readReg64 .x0 = (described t).readReg64 .x0 :=
    bs.2.2.2.1.trans (entryS.2.2.2.2.1.trans (prefixPtr.trans (at'.2.2.2.2.1.symm.trans bt.2.2.2.1.symm)))
  have dst : (described s).readReg64 .x11 = (described t).readReg64 .x11 :=
    bs.2.2.2.2.2.1.trans ((congrArg (· + 232#64) enteredSP).trans bt.2.2.2.2.2.1.symm)
  obtain ⟨_, cs, ct⟩ := copyPrefix_matched profile base _ _ words gs.placement gt.placement
    (fs.keepsCode codeS) (ft.keepsCode codeT) ps pt ls lt descriptorSP src dst
  have xs := LinkedReplay.from cs (linkLocal (prefixInstructions_permitted words))
  have xt := LinkedReplay.from ct (linkLocal (prefixInstructions_permitted words))
  have es := prefix_effect (described s) words gs.placement words le_rfl
  have et := prefix_effect (described t) words gt.placement words le_rfl
  have target {u : State} (pc : (described u).pc = base + 48#64) (grants : OpeningGrants u words) :
      (copied u words).pc = base + 64#64 := by
    rw [copied, (prefix_effect _ _ grants.placement _ le_rfl).pc, if_neg (Nat.lt_irrefl words), pc, BitVec.add_assoc]
    rfl
  obtain ⟨_, lastS, lastT, finishCost⟩ := HashCall.init.handoff_matched profile base _ _ (target ps gs) (target pt gt)
    (xs.keepsCode (fs.keepsCode codeS)) (xt.keepsCode (ft.keepsCode codeT))
    (es.status.trans ls) (et.status.trans lt) (es.stack.trans (descriptorSP.trans et.stack.symm))
  refine ⟨_, (fs.append xs).append lastS, ((front.symm ▸ ft).append xt).append lastT, ?_⟩
  rw [List.length_append, List.length_append, List.length_append, cs.event_count, prefixInstructions_count,
    finishCost, Crypto.HMACSHA256.ARM64.decodedEvents_length, Crypto.HMACSHA256.ARM64.decodedEvents_length]
  simp [wrapperEnter, wrapperHeader, HashCall.arguments, initArgs]
  omega

end Crypto.Ed25519.Hash.ARM64
