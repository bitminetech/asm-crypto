import Proofs.X25519Invert.ARM64Multiply

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters preparedCallEvents prepared_call_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.X25519.Mul.Standard.ARM64 (publicArgs public_trace image_decodes)

def CallSite.events (site : CallSite) (s : Arm64.State) : List InstructionObservation :=
  preparedCallEvents site.operands site.displacement s ++ decodedEvents mulProgram (site.callee s)

theorem CallSite.events_path (site : CallSite) {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (loaded : (image base).CodeLoaded s.mem) (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (res : MultiplyResources (site.callee s)) :
    LinkedReplay base s (site.events s) (productCall site s) ∧
      Crypto.Poly1305.ARM64.Replay (Routine.multiply.image base) (site.callee s) mulProgram
        (decodedEvents mulProgram (site.callee s)) (productCall site s) := by
  let prep := site.prepare s
  have args := site.prepare_effect s
  have ready : prep.status = .Running := args.2.2.2.2.2.2.trans live
  have atCall : prep.pc = base + BitVec.ofNat 64 site.offset := by
    rw [args.2.2.2.1, pc, BitVec.add_assoc]
    cases site <;> rfl
  obtain ⟨_, head⟩ := fragment_replay site.prepare_checked pc loaded ready
  have setup := LinkedReplay.ofLocal (routine := .invert) head (checkStraightLine_permitted site.prepare_checked)
  obtain ⟨_, ⟨events, body⟩, _⟩ := site.multiplyReplay atCall (setup.keeps_code loaded) ready
    (setup.keeps_code mulLoaded) res.arguments res.stackAligned res.localStack
  have call := site.linkedCall atCall (setup.keeps_code loaded) ready
  have callee := LinkedReplay.ofLocal (routine := .multiply) body (checkStraightLine_permitted image_decodes)
  have observations : events = decodedEvents mulProgram (site.callee s) := body.decoded_events
  refine ⟨?_, ?_⟩
  · unfold CallSite.events preparedCallEvents
    rw [← head.decoded_events, ← observations]
    simpa only [CallSite.prepare, CallSite.instruction] using (setup.append call).append callee
  · rw [← observations]
    exact body

private theorem prepare_observations (site : CallSite) {s t : Arm64.State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents site.operands s = decodedEvents site.operands t := by
  cases site <;>
    change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩,
    ⟨t.pc + 4#64, t.pc + 4#64 + 4#64, t.sp, t.sp, []⟩,
    ⟨t.pc + 4#64 + 4#64, t.pc + 4#64 + 4#64 + 4#64, t.sp, t.sp, []⟩]
  all_goals rw [pc, sp]

private theorem public_callee (site : CallSite) {s t : Arm64.State}
    (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (input : s.readReg64 .x21 = t.readReg64 .x21) : PublicRegisters publicArgs (site.callee s) (site.callee t) := by
  obtain ⟨s0, s1, s2, sPC, sSP, _, _⟩ := site.prepare_effect s
  obtain ⟨t0, t1, t2, tPC, tSP, _, _⟩ := site.prepare_effect t
  have samePC : (site.prepare s).pc = (site.prepare t).pc := sPC.trans ((congrArg (· + 12#64) pc).trans tPC.symm)
  have sameSP : (site.prepare s).sp = (site.prepare t).sp := sSP.trans (stack.trans tSP.symm)
  have callPC : (site.callee s).pc = (site.callee t).pc := by
    unfold CallSite.callee CallSite.enter CallSite.instruction
    rw [Crypto.Poly1305.ARM64.call_state, Crypto.Poly1305.ARM64.call_state]
    exact congrArg (· + site.displacement) samePC
  have left : site.left s = site.left t := by cases site <;> simp [CallSite.left, stack]
  have right : site.right s = site.right t := by cases site <;> simp [CallSite.right, stack, input]
  have output : site.output s = site.output t := by cases site <;> simp [CallSite.output, stack]
  exact ⟨callPC, (site.enter_stack _).trans (sameSP.trans (site.enter_stack _).symm), by
    intro r hr
    simp only [publicArgs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (site.enter_keeps (site.prepare s) (by decide : (0#5 : BitVec 5) ≠ 30#5)).trans
        (s0.trans (left.trans (t0.symm.trans
          (site.enter_keeps (site.prepare t) (by decide : (0#5 : BitVec 5) ≠ 30#5)).symm)))
    · exact (site.enter_keeps (site.prepare s) (by decide : (1#5 : BitVec 5) ≠ 30#5)).trans
        (s1.trans (right.trans (t1.symm.trans
          (site.enter_keeps (site.prepare t) (by decide : (1#5 : BitVec 5) ≠ 30#5)).symm)))
    · exact (site.enter_keeps (site.prepare s) (by decide : (2#5 : BitVec 5) ≠ 30#5)).trans
        (s2.trans (output.trans (t2.symm.trans
          (site.enter_keeps (site.prepare t) (by decide : (2#5 : BitVec 5) ≠ 30#5)).symm)))
    · exact (site.link _).trans ((congrArg (· + 4#64) samePC).trans (site.link _).symm)⟩

theorem CallSite.events_public (site : CallSite) {base : BitVec 64} {s t : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset) (samePC : s.pc = t.pc) (sameSP : s.sp = t.sp)
    (loadS : (image base).CodeLoaded s.mem) (loadT : (image base).CodeLoaded t.mem)
    (mulS : (Routine.multiply.image base).CodeLoaded s.mem) (mulT : (Routine.multiply.image base).CodeLoaded t.mem)
    (sameInput : s.readReg64 .x21 = t.readReg64 .x21)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (resS : MultiplyResources (site.callee s)) (resT : MultiplyResources (site.callee t)) :
    site.events s = site.events t := by
  have left := (site.events_path pc loadS mulS liveS resS).2
  have right := (site.events_path (samePC.symm.trans pc) loadT mulT liveT resT).2
  have body := public_trace left right (public_callee site samePC sameSP sameInput)
  have sInfo := site.prepare_effect s
  have tInfo := site.prepare_effect t
  have prep := prepared_call_public site.displacement (prepare_observations site samePC sameSP)
    (sInfo.2.2.2.1.trans ((congrArg (· + 12#64) samePC).trans tInfo.2.2.2.1.symm))
    (sInfo.2.2.2.2.1.trans (sameSP.trans tInfo.2.2.2.2.1.symm))
  exact congrArg₂ List.append prep body

end Crypto.X25519.Invert.ARM64
