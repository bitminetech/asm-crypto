import Proofs.Ed25519PublicKey.X86CallerSHAUpdateData
import Proofs.Ed25519PublicKey.X86LinkedHashTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 8192 in
theorem seedWrapperInit_enteredPath {windows base auth s}
    (c : SeedWrapperInitMemory (imageBase windows base .sha512) auth s) :
    LinkedPath windows base auth s (wrapperInitEntry s) := by
  let wrapper := imageBase windows base .sha512
  have p := seedWrapperInit_placement c
  obtain ⟨_, first, _⟩ := seedReplay_matched p.setup p.setup rfl
  have setup := LinkedReplay.fromScalar (routine := .sha512) (fun _ => rfl) first
  have call := seedCall_replays wrapperImage wrapper auth (wrapperInitSite s) 26 49#64 (by decide) wrapper_calls.1 p.call
  have jump := linkedCall (routine := .sha512) (fun _ => rfl) call
  exact ⟨_, setup.append jump⟩

set_option maxRecDepth 8192 in
theorem seedWrapperInit_linkedPath {windows base auth s}
    (c : SeedWrapperInitMemory (imageBase windows base .sha512) auth s) :
    LinkedPath windows base auth s (wrapperInitialized s) := by
  let wrapper := imageBase windows base .sha512
  have p := seedWrapperInit_placement c
  obtain ⟨_, traced⟩ := seedWrapperInit_enteredPath c
  have initText : loaded Crypto.SHA512.X86Code (wrapper + 80#64) (wrapperInitEntry s) := by
    rw [← wrapperPaths_decode.1]
    exact traced.keepsText c.initBytes c.initCode
  obtain ⟨_, init⟩ := Crypto.SHA512.X86_64.path p.initPC p.initLive initText p.initGrants c.initCode.separate
  have leaf := LinkedReplay.fromMultiply (routine := .shaInit) (fun _ => by
    rw [(wrapperOffsets windows base).1, ← wrapperPaths_decode.1]; rfl) init
  exact ⟨_, traced.append leaf⟩

structure SeedWrapperUpdateDispatch (base : Val) (auth : Authority) (s : Cpu) : Prop where
  prepare : WrapperAccess base auth (wrapperInitialized s) updateArgs
  call : SeedCallPlacement wrapperImage base auth (wrapperUpdateSite s) 37 134#64

set_option maxRecDepth 8192 in
theorem seedWrapper_updateDispatch {windows base auth s}
    (c : SeedWrapperInitMemory (imageBase windows base .sha512) auth s)
    (inv : SeedInitReferenceRead (imageBase windows base .sha512) s)
    (target : canonical (imageBase windows base .sha512 + 176#64) = true) :
    SeedWrapperUpdateDispatch (imageBase windows base .sha512) auth s := by
  let wrapper := imageBase windows base .sha512
  obtain ⟨_, earlier⟩ := seedWrapperInit_linkedPath c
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

end Crypto.Ed25519.PublicKey.X86_64
