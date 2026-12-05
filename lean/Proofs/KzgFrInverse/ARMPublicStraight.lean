import Proofs.KzgFrInverse.ARMInitialize
import Proofs.KzgFrInverse.ARMPublicScan
import Proofs.KzgFrInverse.ARMCopyTrace

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters checkPublicFragment replay_public)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents saveCode save_code_events enter_code)

theorem split_replay {program : Program} (a b : List Instr) {s out : State} {events : List InstructionObservation}
    (walk : Replay program s (a ++ b) events out) :
    ∃ ea eb, events = ea ++ eb ∧ Replay program s a ea (runDecoded a s) ∧
      Replay program (runDecoded a s) b eb out := by
  induction a generalizing s events with
  | nil => exact ⟨[], events, rfl, .nil _ walk.running, walk⟩
  | cons i tail ih =>
    cases walk with
    | step running site fetch later =>
      obtain ⟨left, right, exactEvents, before, after⟩ := ih later
      exact ⟨_ :: left, right, congrArg (_ :: ·) exactEvents, .step running site fetch before, after⟩

private theorem public_cursors {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (source : s.readReg64 .x11 = t.readReg64 .x11) (dest : s.readReg64 .x12 = t.readReg64 .x12) :
    PublicRegisters [11#5, 12#5] s t := by
  refine ⟨pc, sp, ?_⟩
  intro r known
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl
  · exact source
  · exact dest

private def setupAllocate : Instr := .addSubImm .W64 .SUB .sp .sp 64 false

private def setupAssign : List Instr :=
  [Crypto.X25519.Mul.ARM64.mov .x19 .x0, Crypto.X25519.Mul.ARM64.mov .x20 .x2,
   .addSubImm .W64 .ADD .x11 .x1 0 false, .addSubImm .W64 .ADD .x12 .sp 32 false]

theorem save_public {img : Program} {s t : State} {a b : List InstructionObservation}
    (first : Replay img s (saveCode 96#64) a (runDecoded (saveCode 96#64) s))
    (second : Replay img t (saveCode 96#64) b (runDecoded (saveCode 96#64) t))
    (gs : SaveGrants s) (gt : SaveGrants t) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    a = b ∧ PublicRegisters [] (runDecoded (saveCode 96#64) s) (runDecoded (saveCode 96#64) t) := by
  have same : a = b := by
    rw [first.decoded_events, second.decoded_events,
      save_code_events s 96#64 gs.aligned gs.saveAligned gs.writes, save_code_events t 96#64 gt.aligned gt.saveAligned gt.writes, pc, sp]
  refine ⟨same, ?_⟩
  rw [enter_code s _ gs.aligned gs.saveAligned gs.writes, enter_code t _ gt.aligned gt.saveAligned gt.writes]
  exact ⟨congrArg (· + 28#64) pc, congrArg (· - 96#64) sp, by intro _ h; contradiction⟩

private theorem setup_public {img : Program} {s t u v : State} {a b : List InstructionObservation}
    (left : Replay img s setup a u) (right : Replay img t setup b v)
    (gs : SaveGrants s) (gt : SaveGrants t) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    a = b ∧ PublicRegisters [] u v := by
  have shape : setup = saveCode 96#64 ++ ([setupAllocate] ++ setupAssign) := rfl
  rw [shape] at left right
  obtain ⟨p, restP, allP, preP, laterP⟩ := split_replay (saveCode 96#64) _ left
  obtain ⟨q, restQ, allQ, preQ, laterQ⟩ := split_replay (saveCode 96#64) _ right
  obtain ⟨same, cursor⟩ := save_public preP preQ gs gt pc sp
  obtain ⟨allocP, tailP, tailEqP, reserveP, bodyP⟩ := split_replay [setupAllocate] setupAssign laterP
  obtain ⟨allocQ, tailQ, tailEqQ, reserveQ, bodyQ⟩ := split_replay [setupAllocate] setupAssign laterQ
  have moveSP := sp_immediate_observation_eq .SUB 64 false _ _ cursor.pc cursor.stack
  have allocTrace : allocP = allocQ := by
    rw [reserveP.decoded_events, reserveQ.decoded_events]
    exact congrArg (fun e => [e]) moveSP
  have after : PublicRegisters [] (runDecoded [setupAllocate] (runDecoded (saveCode 96#64) s))
      (runDecoded [setupAllocate] (runDecoded (saveCode 96#64) t)) := by
    refine ⟨congrArg InstructionObservation.nextPC moveSP, congrArg InstructionObservation.nextSP moveSP, ?_⟩
    intro _ h
    contradiction
  have last := replay_public bodyP bodyQ after (by intro h; contradiction) (by decide +kernel)
  refine ⟨?_, last.2⟩
  rw [allP, allQ, tailEqP, tailEqQ, same, allocTrace, last.1]

private theorem literal_public {base : Word} {s t u v : State} {evS evT : List InstructionObservation}
    (left : Replay (imageAt base .power) s setOne evS u)
    (right : Replay (imageAt base .power) t setOne evT v)
    (pcS : s.pc = powerBase base + 0x40#64) (pcT : t.pc = powerBase base + 0x40#64)
    (stack : s.sp = t.sp) : evS = evT := by
  rw [one_program] at left right
  obtain ⟨a, aa, rfl, locateS, storeS⟩ := split_replay pointAtOne (copyAt 0 ++ copyAt 16) left
  obtain ⟨b, bb, rfl, locateT, storeT⟩ := split_replay pointAtOne (copyAt 0 ++ copyAt 16) right
  have localPublic : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, stack, by intro _ h; contradiction⟩
  obtain ⟨same, after⟩ := replay_public locateS locateT localPublic (by intro h; contradiction) (by decide +kernel)
  rw [one_pointer_effect, one_pointer_effect] at after
  rw [one_pointer_effect] at storeS storeT
  have srcS := one_pointer s (powerBase base) pcS
  have srcT := one_pointer t (powerBase base) pcT
  have cursors := public_cursors after.pc after.stack (srcS.1.trans srcT.1.symm)
    (srcS.2.1.trans (stack.trans srcT.2.1.symm))
  have copies := (replay_public storeS storeT cursors (by intro h; contradiction) (by decide +kernel)).1
  rw [same, copies]

theorem init_observes {base : Word} {s : State} (start : InitialGrants s)
    (pc : s.pc = powerBase base) (loaded : (imageAt base .power).CodeLoaded s.mem)
    (live : s.status = .Running) :
    ∃ events, Replay (imageAt base .power) s powerEnter events (initialized s) := by
  have effect := initialization_effect s start
  have alive := (congrArg State.status effect).trans ((initialization_result s start).2.2.1.trans live)
  have atEntry : s.pc = powerBase base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨events, replay⟩ := fragment_replay power_entry_fetched atEntry loaded alive
  rw [effect] at replay
  exact ⟨events, replay⟩

private theorem public_set_counter {img : Program} {s t u v : State} {x y : List InstructionObservation}
    (a : Replay img s [Crypto.X25519.Mul.ARM64.movz .x21 255] x u)
    (b : Replay img t [Crypto.X25519.Mul.ARM64.movz .x21 255] y v)
    (known : PublicRegisters [] s t) : x = y :=
  (replay_public a b known (by intro impossible; contradiction) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 700000 in
private theorem init_trace_eq {base : Word} {s t u v : State} {e f : List InstructionObservation}
    (a : Replay (imageAt base .power) s powerEnter e u)
    (b : Replay (imageAt base .power) t powerEnter f v)
    (gs : InitialGrants s) (gt : InitialGrants t)
    (pcS : s.pc = powerBase base) (pcT : t.pc = powerBase base)
    (sameStack : s.sp = t.sp) (src : s.readReg64 .x1 = t.readReg64 .x1) : e = f := by
  rw [power_entry_split] at a b
  simp only [List.append_assoc] at a b
  obtain ⟨preS, restS, traceS, startS, restS⟩ := split_replay setup _ a
  obtain ⟨preT, restT, traceT, startT, restT⟩ := split_replay setup _ b
  obtain ⟨prepTrace, prepPair⟩ := setup_public startS startT gs.save gt.save (pcS.trans pcT.symm) sameStack
  rw [setup_effect s gs.save, setup_effect t gt.save] at prepPair
  rw [setup_effect s gs.save] at restS
  rw [setup_effect t gt.save] at restT
  have srcS := (setup_state s).2.2.2.2.1
  have srcT := (setup_state t).2.2.2.2.1
  have dstS := (setup_state s).2.2.2.2.2.1
  have dstT := (setup_state t).2.2.2.2.2.1
  have dst : powerLocals s = powerLocals t := congrArg (· - 160#64) sameStack
  have cursorsAgree := public_cursors prepPair.pc prepPair.stack (srcS.trans (src.trans srcT.symm))
    (dstS.trans ((congrArg (· + 32#64) dst).trans dstT.symm))
  obtain ⟨copiesS, lastS, bodyS, cpS, oneS⟩ := split_replay (copyPair ++ copyPair) _ restS
  obtain ⟨copiesT, lastT, bodyT, cpT, oneT⟩ := split_replay (copyPair ++ copyPair) _ restT
  have rs : Crypto.P256.ModAdd.ARM64.ReadBlock (setupState s).mem ((setupState s).readReg64 .x11) := by
    rw [srcS, (setup_state s).2.2.2.1]; exact gs.inputRead
  have rt : Crypto.P256.ModAdd.ARM64.ReadBlock (setupState t).mem ((setupState t).readReg64 .x11) := by
    rw [srcT, (setup_state t).2.2.2.1]; exact gt.inputRead
  have ws : Crypto.P256.ModAdd.ARM64.WriteBlock (setupState s).mem ((setupState s).readReg64 .x12) := by
    rw [dstS, (setup_state s).2.2.2.1]; exact gs.inputWrite
  have wt : Crypto.P256.ModAdd.ARM64.WriteBlock (setupState t).mem ((setupState t).readReg64 .x12) := by
    rw [dstT, (setup_state t).2.2.2.1]; exact gt.inputWrite
  have copySame := copy_trace_eq cpS cpT rs rt ws wt cursorsAgree
  have inputStack : (afterInput s).sp = (afterInput t).sp :=
    (after_input s gs.toInputGrants).sp.trans (dst.trans (after_input t gt.toInputGrants).sp.symm)
  obtain ⟨literalS, counterS, endingS, litS, setS⟩ := split_replay setOne _ oneS
  obtain ⟨literalT, counterT, endingT, litT, setT⟩ := split_replay setOne _ oneT
  have litPCs : (afterInput s).pc = powerBase base + 0x40#64 := (after_input s gs.toInputGrants).pc.trans (congrArg (· + 0x40#64) pcS)
  have litPCt : (afterInput t).pc = powerBase base + 0x40#64 := (after_input t gt.toInputGrants).pc.trans (congrArg (· + 0x40#64) pcT)
  have litTrace := literal_public litS litT litPCs litPCt inputStack
  have oneAfterS := after_one s gs
  have oneAfterT := after_one t gt
  have sameStart : s.pc = t.pc := pcS.trans pcT.symm
  have afterPC : (afterOne s).pc = (afterOne t).pc := oneAfterS.pc.trans
    ((congrArg (fun pc : Word => pc + 0x5c#64) sameStart).trans oneAfterT.pc.symm)
  have afterSP : (afterOne s).sp = (afterOne t).sp := oneAfterS.sp.trans (dst.trans oneAfterT.sp.symm)
  have knownOne := (⟨afterPC, afterSP, fun _ h => False.elim (List.not_mem_nil h)⟩ :
    PublicRegisters [] (afterOne s) (afterOne t))
  change Replay (imageAt base .power) (afterOne s) [Crypto.X25519.Mul.ARM64.movz .x21 255] counterS u at setS
  change Replay (imageAt base .power) (afterOne t) [Crypto.X25519.Mul.ARM64.movz .x21 255] counterT v at setT
  have tail := public_set_counter setS setT knownOne
  rw [traceS, traceT, bodyS, bodyT, endingS, endingT, prepTrace, copySame, litTrace, tail]

theorem init_paired {base : Word} {s t : State} (gs : InitialGrants s) (gt : InitialGrants t)
    (pcS : s.pc = powerBase base) (pcT : t.pc = powerBase base)
    (loadedS : (imageAt base .power).CodeLoaded s.mem) (loadedT : (imageAt base .power).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (sameStack : s.sp = t.sp)
    (src : s.readReg64 .x1 = t.readReg64 .x1) :
    ∃ events, events.length = 24 ∧ LinkedExecution (imageAt base) s events (initialized s) ∧ LinkedExecution (imageAt base) t events (initialized t) := by
  obtain ⟨e, a⟩ := init_observes gs pcS loadedS liveS
  obtain ⟨f, b⟩ := init_observes gt pcT loadedT liveT
  have linkedS := replay_linked (imageAt := imageAt base) (routine := Image.power) a
    (checkStraightLine_permitted power_entry_fetched)
  have linkedT := replay_linked (imageAt := imageAt base) (routine := Image.power) b
    (checkStraightLine_permitted power_entry_fetched)
  have eq := init_trace_eq a b gs gt pcS pcT sameStack src
  exact ⟨e, a.event_count, linkedS, eq.symm ▸ linkedT⟩

end Crypto.Kzg.FrInverse.ARM64
