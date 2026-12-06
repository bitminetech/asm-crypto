import Proofs.SHA512OneShot.X86CallerTailTrace
import Proofs.SHA512OneShot.X86CallerFinalData
import Proofs.Ed25519PublicKey.X86SHAFinalSaveAdmission

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText fragment_keepsText twoRegisterMoves_observed
  blockObservation_eq_scalar callerEnter_tracePublic SHAFinalSaveMemory seedFinal_saveFromMemory)

private theorem wrapperFetch (base : Val) :
    ∀ v, Crypto.X86_64.FieldReplay.fetch seedDecode wrapperImage base v = routineFetch base .wrapper v := by
  intro v
  simp [routineFetch, Routine.image, Routine.address, Routine.offset]

theorem finalFetch (base : Val) :
    ∀ v, Crypto.X86_64.FieldReplay.fetch seedDecode finalImage (base + 400#64) v = routineFetch base .final v :=
  fun _ => rfl

structure FinalDispatch (base : Val) (auth : Authority) (s : Cpu) (m : Crypto.Reference.ByteList) : Prop where
  prepare : WrapperAccess base auth (callerUpdated s m) finalArgs
  call : SeedCallPlacement wrapperImage base auth (callerFinalSite s m) 48 347#64

set_option maxRecDepth 8192 in
private theorem finalDispatch {base s m extent auth} (call : CallerEntry base s m extent auth)
    (loaded : loaded wrapperImage base (callerUpdated s m)) :
    FinalDispatch base (logicalAuthority base s m extent) s m := by
  let s' := callerUpdated s m
  let args := callerFinalSite s m
  have ready := callerUpdateReturn call
  have control := finalizeArgs_control s' ready.live
  have code : Crypto.Poly1305.X86_64.CodeAuthority wrapperImage base (logicalAuthority base s m extent) := by
    simpa using codeAuthority call wrapperImage 0 (by decide +kernel)
  have prepare : WrapperAccess base (logicalAuthority base s m extent) s' finalArgs :=
    fragmentPlacement_fromText (off := 42) (by decide +kernel) ready.pc loaded code
      ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ control.2.1
  have pos : args.rip = base + BitVec.ofNat 64 48 := by
    rw [show args.rip = _ from control.1, show s'.rip = _ from ready.pc, BitVec.add_assoc]
    rfl
  have stack : args.regs.get .rsp = s.regs.get .rsp - 264#64 := control.2.2.trans ready.stack
  refine ⟨prepare, ⟨pos, fragment_keepsText prepare code loaded, control.2.1, ⟨?_, ?_⟩, ?_⟩⟩
  · rintro p ⟨j, fit, rfl⟩
    rw [pos, BitVec.add_assoc, ← BitVec.ofNat_add]
    have width : 53 ≤ Crypto.Keccak256.byteLength wrapperImage := by decide +kernel
    exact code.code _ (by change j < 5 at fit; omega)
  · intro a member p byte
    rw [seedCallAccess, List.mem_singleton] at member
    subst a
    obtain ⟨j, fit, rfl⟩ := byte
    change canonical (args.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧ _
    rw [stack, BitVec.sub_sub]
    exact frameByte_write call 272 j (by decide) (by change j < 8 at fit; omega)
  · rw [pos, BitVec.add_assoc, BitVec.add_assoc]
    simpa using ((codeAuthority call finalImage 400 (by decide +kernel)).code 0 (by decide +kernel)).1

set_option maxRecDepth 8192 in
theorem callerFinalize_trace {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (inPtr : s.regs.get .rdi = t.regs.get .rdi)
    (offset : m.offset = n.offset) (size : m.bytes.size = n.bytes.size) :
    ∃ es, LinkedReplay base (logicalAuthority base s m extentS) s es (callerFinalizeSaved s m) ∧
      LinkedReplay base (logicalAuthority base t n extentT) t es (callerFinalizeSaved t n) ∧
      es.length ≤ 10008 * (messageBlocks m.bytes.data).length + 2440 := by
  obtain ⟨_, p, q, bound⟩ := callerUpdate_trace left right sp inPtr offset size
  have cs : Crypto.Poly1305.X86_64.CodeAuthority wrapperImage base (logicalAuthority base s m extentS) := by
    simpa using codeAuthority left wrapperImage 0 (by decide +kernel)
  have ct : Crypto.Poly1305.X86_64.CodeAuthority wrapperImage base (logicalAuthority base t n extentT) := by
    simpa using codeAuthority right wrapperImage 0 (by decide +kernel)
  have va := callerUpdateReturn left
  have vb := callerUpdateReturn right
  have a := finalDispatch left (p.keepsText left.image.wrapper cs)
  have b := finalDispatch right (q.keepsText right.image.wrapper ct)
  obtain ⟨_, argsS, argsT⟩ := seedReplay_matched a.prepare b.prepare
    (twoRegisterMoves_observed _ _ _ _ va.live vb.live (va.pc.trans vb.pc.symm))
  have stack := va.stack.trans ((congrArg (fun p : Val => p - 264#64) sp).trans vb.stack.symm)
  have boundA := finalizeArgs_control (callerUpdated s m) va.live
  have boundB := finalizeArgs_control (callerUpdated t n) vb.live
  have nextSP := boundA.2.2.trans (stack.trans boundB.2.2.symm)
  obtain ⟨_, callS, callT, callBound⟩ := call_matched (wrapperFetch base) a.call b.call
    (by decide) wrapper_calls.2.2.1 nextSP
  have jumpS := (p.append (LinkedReplay.fromScalar (wrapperFetch base) argsS)).append callS
  have jumpT := (q.append (LinkedReplay.fromScalar (wrapperFetch base) argsT)).append callT
  have saveMem {u g extent auth} (call : CallerEntry base u g extent auth) {es}
      (trace : LinkedReplay base (logicalAuthority base u g extent) u es (callerFinalizeEntry u g))
      (place : SeedCallPlacement wrapperImage base (logicalAuthority base u g extent) (callerFinalSite u g) 48 347#64) :
        SHAFinalSaveMemory (base + 400#64) (logicalAuthority base u g extent) (callerFinalizeEntry u g) := by
    have native := seedCall_replays wrapperImage base _ (callerFinalSite u g) 48 347#64 (by decide) wrapper_calls.2.2.1 place
    have code := codeAuthority call finalImage 400 (by decide +kernel)
    have pc : (callerFinalizeEntry u g).rip = base + 400#64 := by
      rw [show (callerFinalizeEntry u g).rip = _ from native.pc, place.site, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    refine ⟨native.live, pc, trace.keepsText call.image.finish code, code, ?_⟩
    intro j fit
    rw [launchStack call, BitVec.sub_sub]
    exact frameByte_write call 320 j (by decide) (by omega)
  have memS := saveMem left jumpS a.call
  have memT := saveMem right jumpT b.call
  have savedEq : blockObservation finalSaveCode (callerFinalizeEntry s m) = blockObservation finalSaveCode (callerFinalizeEntry t n) := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact callerEnter_tracePublic 8 4 (memS.pc.trans memT.pc.symm)
      ((launchStack left).trans ((congrArg (fun p : Val => p - 272#64) sp).trans (launchStack right).symm)) memS.live memT.live
  obtain ⟨_, saveS, saveT⟩ := seedReplay_matched (seedFinal_saveFromMemory memS) (seedFinal_saveFromMemory memT) savedEq
  refine ⟨_, jumpS.append (LinkedReplay.fromScalar (finalFetch base) saveS),
    jumpT.append (LinkedReplay.fromScalar (finalFetch base) saveT), ?_⟩
  simp only [List.length_append, argsS.event_count, saveS.event_count, callBound]
  have short : finalArgs.length + finalSaveCode.length ≤ 32 := by decide +kernel
  omega

end Crypto.SHA512OneShot.X86_64
