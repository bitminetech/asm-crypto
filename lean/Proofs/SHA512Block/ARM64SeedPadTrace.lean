import Proofs.SHA512Block.ARM64SeedPadLoopTrace
import Proofs.SHA512Block.ARM64SeedPadViewsTrace
import Proofs.Poly1305.ARM64MacTraceModel

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.Reference.SHA512Block (Word)

def seedPadTraceCode : List Arm64.Instr :=
  seedMarkerCode ++ paddingLoopCode 95 ++ zeroTestCode ++ seedSkipCode ++ seedLengthCode

theorem seedPadTraceCode_local : seedPadTraceCode.all Crypto.Poly1305.ARM64.localInstruction = true := by
  have marked : seedMarkerCode.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
  have test : zeroTestCode.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
  have skip : seedSkipCode.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
  have length : seedLengthCode.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
  simp [seedPadTraceCode, paddingLoopCode_local, marked, test, skip, length]

private theorem postZero_tracePublic {img s t u v x y} (a : Replay img s zeroTestCode x u)
    (b : Replay img t zeroTestCode y v) (c : PublicRegisters [10#5] s t) : x = y :=
  (replay_public a b c (by intro impossible; contradiction) (by decide +kernel)).1

private theorem finalPadRun_stack (s : Arm64.State) (a : SeedPadPlacement s) : (finalPadRun s).sp = s.sp := by
  let marker := markerRun s
  let zeroed := seedZeroPrefix marker 95
  have marked := seedMarker_effect s a.marker
  have body := seedZeroPrefix_effect marker marked.cursor a.zero 95 (by decide)
  have exit := zeroTest_effect zeroed ⟨128, by decide⟩ body.cursor
  exact exit.stack.trans (body.stack.trans marked.stack)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedPad_tracePublic_at {bytes : List (Array UInt8)} {base : Word} {s t : Arm64.State}
    (check : checkStraightLine (routineImage bytes) 40 seedMarkerCode = true)
    (testCheck : checkStraightLine (routineImage bytes) 60 zeroTestCode = true)
    (lengthCheck : checkStraightLine (routineImage bytes) 128 seedLengthCode = true)
    (skipCheck : checkStraightLine (routineImage bytes) 80 seedSkipCode = true)
    (storeCheck : checkStraightLine (routineImage bytes) 68 zeroByteCode = true)
    (a : SeedPadPlacement s) (b : SeedPadPlacement t)
    (pcS : s.pc = base + 40#64) (pcT : t.pc = base + 40#64)
    (textS : (routineImage bytes base).CodeLoaded s.mem) (textT : (routineImage bytes base).CodeLoaded t.mem)
    (aliveS : s.status = .Running) (aliveT : t.status = .Running) (sp : s.sp = t.sp)
    (ctx : s.readReg64 .x19 = t.readReg64 .x19) (buffer : s.readReg64 .x21 = t.readReg64 .x21) :
    ∃ e, Replay (routineImage bytes base) s seedPadTraceCode e (finalPadLength s) ∧
      Replay (routineImage bytes base) t seedPadTraceCode e (finalPadLength t) := by
  let u := markerRun s
  let v := markerRun t
  have p := seedMarker_effect s a.marker
  have q := seedMarker_effect t b.marker
  have uPC : u.pc = base + 60#64 := by rw [show u.pc = _ from p.pc, pcS, BitVec.add_assoc]; rfl
  have vPC : v.pc = base + 60#64 := by rw [show v.pc = _ from q.pc, pcT, BitVec.add_assoc]; rfl
  obtain ⟨start, first⟩ := fragment_replay check pcS textS (p.status.trans aliveS)
  obtain ⟨_, second⟩ := fragment_replay check pcT textT (q.status.trans aliveT)
  have marked := first.decoded_events.trans
    ((seedMarker_tracePublic a.marker b.marker (pcS.trans pcT.symm) sp ctx buffer).trans second.decoded_events.symm)
  have mappedS := first.keeps_code (checkStraightLine_permitted check) textS
  have mappedT := second.keeps_code (checkStraightLine_permitted check) textT
  have pSp := p.stack.trans (sp.trans q.stack.symm)
  obtain ⟨zeros, x, y⟩ := paddingLoop_tracePublic_at testCheck storeCheck uPC vPC mappedS mappedT
    (p.status.trans aliveS) (q.status.trans aliveT) p.cursor q.cursor a.zero b.zero pSp
    (p.buffer.trans (buffer.trans q.buffer.symm)) 95 (by decide)
  let xs := seedZeroPrefix u 95
  let ys := seedZeroPrefix v 95
  have endS := seedZeroPrefix_effect u p.cursor a.zero 95 (by decide)
  have endT := seedZeroPrefix_effect v q.cursor b.zero 95 (by decide)
  have stepS := zeroTest_effect xs ⟨128, by decide⟩ endS.cursor
  have stepT := zeroTest_effect ys ⟨128, by decide⟩ endT.cursor
  have liveS := (padControl s a).live.trans aliveS
  have liveT := (padControl t b).live.trans aliveT
  obtain ⟨stop, x'⟩ := fragment_replay testCheck (endS.pc.trans uPC)
    (x.keeps_code (paddingLoopCode_local 95) mappedS) liveS
  obtain ⟨_, y'⟩ := fragment_replay testCheck (endT.pc.trans vPC)
    (y.keeps_code (paddingLoopCode_local 95) mappedT) liveT
  have lastTest : PublicRegisters [10#5] xs ys := by
    refine ⟨endS.pc.trans (uPC.trans (vPC.symm.trans endT.pc.symm)), endS.stack.trans (pSp.trans endT.stack.symm), ?_⟩
    intro r inList
    simp only [List.mem_singleton] at inList
    subst r
    exact endS.cursor.trans endT.cursor.symm
  have sameStop := postZero_tracePublic x' y' lastTest
  have zeroTextS := (x.append x').keeps_code (by simp [paddingLoopCode_local, checkStraightLine_permitted testCheck]) mappedS
  have zeroTextT := (y.append y').keeps_code (by simp [paddingLoopCode_local, checkStraightLine_permitted testCheck]) mappedT
  have skipPCs : (finalPadRun s).pc = base + 80#64 := by
    rw [show (finalPadRun s).pc = _ from stepS.pc, endS.pc, uPC, if_pos rfl, BitVec.add_assoc]
    rfl
  have skipPCt : (finalPadRun t).pc = base + 80#64 := by
    rw [show (finalPadRun t).pc = _ from stepT.pc, endT.pc, vPC, if_pos rfl, BitVec.add_assoc]
    rfl
  have afterS := seedSkip_effect (finalPadRun s) (padControl s a).count
  have afterT := seedSkip_effect (finalPadRun t) (padControl t b).count
  obtain ⟨skip, skippedS⟩ := fragment_replay skipCheck skipPCs zeroTextS (afterS.status.trans liveS)
  obtain ⟨_, skippedT⟩ := fragment_replay skipCheck skipPCt zeroTextT (afterT.status.trans liveT)
  have padStack := (finalPadRun_stack s a).trans (sp.trans (finalPadRun_stack t b).symm)
  have equalSkip := seedSkip_tracePublic (padControl s a).count (padControl t b).count (skipPCs.trans skipPCt.symm) padStack
  have sameSkip := skippedS.decoded_events.trans (equalSkip.trans skippedT.decoded_events.symm)
  have lengthPCs : (finalPadSkipped s).pc = base + 128#64 := by rw [show (finalPadSkipped s).pc = _ from afterS.pc, skipPCs, BitVec.add_assoc]; rfl
  have lengthPCt : (finalPadSkipped t).pc = base + 128#64 := by rw [show (finalPadSkipped t).pc = _ from afterT.pc, skipPCt, BitVec.add_assoc]; rfl
  have lengthS := seedLength_effect (finalPadSkipped s) a.length
  have lengthT := seedLength_effect (finalPadSkipped t) b.length
  obtain ⟨finish, tailS⟩ := fragment_replay lengthCheck lengthPCs
    (skippedS.keeps_code (checkStraightLine_permitted skipCheck) zeroTextS)
      (lengthS.status.trans (afterS.status.trans liveS))
  obtain ⟨_, tailT⟩ := fragment_replay lengthCheck lengthPCt
    (skippedT.keeps_code (checkStraightLine_permitted skipCheck) zeroTextT)
      (lengthT.status.trans (afterT.status.trans liveT))
  have lastPointers : PublicRegisters [19#5, 21#5] (finalPadSkipped s) (finalPadSkipped t) := by
    refine ⟨lengthPCs.trans lengthPCt.symm, afterS.stack.trans (padStack.trans afterT.stack.symm), ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact afterS.context.trans ((padControl s a).context.trans
        (ctx.trans ((padControl t b).context.symm.trans afterT.context.symm)))
    · exact afterS.buffer.trans ((padControl s a).buffer.trans
        (buffer.trans ((padControl t b).buffer.symm.trans afterT.buffer.symm)))
  have sameLength := seedLength_tracePublic tailS tailT lastPointers
  exact ⟨start ++ zeros ++ stop ++ skip ++ finish, ((((first.append x).append x').append skippedS).append tailS),
    (((((marked.symm ▸ second).append y).append (sameStop.symm ▸ y')).append (sameSkip.symm ▸ skippedT)).append
      (sameLength.symm ▸ tailT))⟩


theorem seedPad_tracePublic {base : Word} {s t : Arm64.State} (a : SeedPadPlacement s) (b : SeedPadPlacement t)
    (pcS : s.pc = base + 40#64) (pcT : t.pc = base + 40#64)
    (textS : (seedFinalProgram base).CodeLoaded s.mem) (textT : (seedFinalProgram base).CodeLoaded t.mem)
    (aliveS : s.status = .Running) (aliveT : t.status = .Running) (sp : s.sp = t.sp)
    (ctx : s.readReg64 .x19 = t.readReg64 .x19) (buffer : s.readReg64 .x21 = t.readReg64 .x21) :
    ∃ e, Replay (seedFinalProgram base) s seedPadTraceCode e (finalPadLength s) ∧
      Replay (seedFinalProgram base) t seedPadTraceCode e (finalPadLength t) :=
  seedPad_tracePublic_at (bytes := Crypto.SHA512SeedImage.ARM64.final) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    a b pcS pcT textS textT aliveS aliveT sp ctx buffer

end Crypto.SHA512Block.ARM64
