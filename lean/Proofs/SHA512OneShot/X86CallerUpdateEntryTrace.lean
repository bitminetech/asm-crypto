import Proofs.SHA512OneShot.X86CallerInitTrace
import Proofs.Ed25519PublicKey.X86SHAUpdateDescriptorAdmission
import Proofs.Ed25519PublicKey.X86CallerSHAUpdateAdmission

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Ed25519.PublicKey.X86_64 (SeedWrapperUpdateDispatch seedWrapper_initializedView updateReady_effect fragmentPlacement_fromText
  fragment_keepsText twoRegisterMoves_observed SHAUpdateSaveMemory SHAUpdateDescriptorMemory
  seedUpdate_saveFromMemory seedUpdate_descriptorFromMemory seedUpdateDescriptor_dataEvents updateSave_regs)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

set_option maxRecDepth 8192 in
private theorem callerUpdateDispatch {base s m extent authority es}
    (call : CallerEntry base s m extent authority)
    (earlier : LinkedReplay base (logicalAuthority base s m extent) s es (wrapperInitialized s)) :
    SeedWrapperUpdateDispatch base (logicalAuthority base s m extent) s := by
  let auth := logicalAuthority base s m extent
  let wrapper := base
  have c := callerInitMemory call
  have inv := callerInitData call
  have target : canonical (base + 176#64) = true := by
    simpa using ((codeAuthority call updateImage 176 (by decide +kernel)).code 0 (by decide +kernel)).1
  have text := earlier.keepsText c.wrapperBytes c.wrapperCode
  have initialized := seedWrapper_initializedView c inv
  have args := updateReady_effect (wrapperInitialized s) initialized.live
  have access : WrapperAccess wrapper auth (wrapperInitialized s) updateArgs :=
    fragmentPlacement_fromText (by decide +kernel) initialized.pc text c.wrapperCode
      ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ args.2.1
  have pc : (wrapperUpdateSite s).rip = wrapper + 37#64 := by
    rw [wrapperUpdateSite, args.1, initialized.pc, BitVec.add_assoc]
    rfl
  refine ⟨access, ⟨pc, fragment_keepsText access c.wrapperCode text, args.2.1, ⟨?_, ?_⟩, ?_⟩⟩
  · rintro _ ⟨j, hj, rfl⟩
    change j < 5 at hj
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.wrapperCode.code (37 + j) (by
      have len : 42 ≤ Crypto.Keccak256.byteLength wrapperImage := by decide +kernel
      omega)
  · intro a h p byte
    rw [seedCallAccess, List.mem_singleton] at h
    subst a
    obtain ⟨j, hj, rfl⟩ := byte
    change j < 8 at hj
    have sp : (wrapperUpdateSite s).regs.get .rsp = s.regs.get .rsp - 264#64 :=
      args.2.2.1.trans initialized.stack
    change canonical ((wrapperUpdateSite s).regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧ auth.writable _
    rw [sp, BitVec.sub_sub, show 264#64 + 8#64 = 272#64 from rfl]
    exact c.stack j (by omega)
  · rw [pc]
    simp only [BitVec.add_assoc]
    exact target


private theorem wrapperFetch (base : Val) :
    ∀ v, Crypto.X86_64.FieldReplay.fetch seedDecode wrapperImage base v = routineFetch base .wrapper v := by
  intro v
  simp [routineFetch, Routine.image, Routine.address, Routine.offset]

set_option maxRecDepth 8192 in
theorem callerUpdateEntry_trace {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ events,
      LinkedReplay base (logicalAuthority base s m extentS) s events (wrapperUpdateEntry s) ∧
      LinkedReplay base (logicalAuthority base t n extentT) t events (wrapperUpdateEntry t) ∧
      events.length ≤ 132 := by
  obtain ⟨_, initS, initT, initCount⟩ := callerInit_trace left right sp
  have a := callerUpdateDispatch left initS
  have b := callerUpdateDispatch right initT
  have is_ := callerInitialized left
  have it := callerInitialized right
  have va := updateReady_effect (wrapperInitialized s) is_.live
  have vb := updateReady_effect (wrapperInitialized t) it.live
  obtain ⟨_, prepS, prepT⟩ := seedReplay_matched a.prepare b.prepare
    (twoRegisterMoves_observed _ _ _ _ is_.live it.live (is_.pc.trans it.pc.symm))
  have saveSP : (wrapperUpdateSite s).regs.get .rsp = (wrapperUpdateSite t).regs.get .rsp :=
    va.2.2.1.trans (is_.stack.trans ((congrArg (fun p : Val => p - 264#64) sp).trans
      (it.stack.symm.trans vb.2.2.1.symm)))
  obtain ⟨_, callS, callT, one⟩ := call_matched (wrapperFetch base) a.call b.call (by decide) wrapper_calls.2.1 saveSP
  refine ⟨_, (initS.append (LinkedReplay.fromScalar (wrapperFetch base) prepS)).append callS,
    (initT.append (LinkedReplay.fromScalar (wrapperFetch base) prepT)).append callT, ?_⟩
  simp only [List.length_append, prepS.event_count, one]
  have len : updateArgs.length = 2 := rfl
  omega

end Crypto.SHA512OneShot.X86_64
