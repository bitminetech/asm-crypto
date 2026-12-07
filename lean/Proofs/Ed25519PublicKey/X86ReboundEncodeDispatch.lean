import Proofs.Ed25519PublicKey.X86ReboundPointReference

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority caller_enter_execution enteredCaller entered_caller_state)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)

def reboundEncodeDisplacement : Val := 4688#64 - 66#64

private theorem publicKeyEncodeArgsCursor (s : Cpu) (active : s.ms = none) :
    let out := run publicKeyEncodeArgs s
    out.rip = s.rip + 8#64 ∧ out.ms = none := by
  let next := step (Crypto.Poly1305.X86_64.move .rdi .rbx) s
  have moved := Crypto.Poly1305.X86_64.move_effect s .rdi .rbx active
  have ready : next.ms = none := (congrArg Cpu.ms moved).trans active
  change let out := step ⟨.lea .q .rsi {base := some .rsp, disp := 64#64}, 5⟩ next
    out.rip = _ ∧ out.ms = _
  rw [step_lea .q .rsi _ ready rfl]
  simp [show next.rip = _ from congrArg Cpu.rip moved, BitVec.add_assoc, ready]

structure ReboundEncodeDispatch (windows : Bool) (base : Val) (auth : Authority) (s called : Cpu) : Prop where
  text : loaded encodeImage (base + 4688#64) called
  pc : called.rip = base + 4688#64
  stack : called.regs.get .rsp = s.regs.get .rsp - 256#64
  out : called.regs.get .rdi = s.regs.get .rsi
  source : called.regs.get .rsi = s.regs.get .rsp - 184#64
  link : called.mem.readSize .q (called.regs.get .rsp) =
    base + 66#64
  active : called.ms = none


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem reboundEncoder_dispatch {windows base auth s parent}
    (entry : PublicKeyEntryMemory base auth s)
    (prefixRun : Replay windows base auth s prior parent)
    (priorPC : parent.rip = base + 53#64)
    (priorSP : parent.regs.get .rsp = s.regs.get .rsp - 248#64)
    (priorDst : parent.regs.get .rbx = s.regs.get .rsi)
    (priorLive : parent.ms = none)
    (encoding : loaded encodeImage (base + 4688#64) s)
    (code : CodeAuthority encodeImage (base + 4688#64) auth) :
    ReboundEncodeDispatch windows base auth s
      (step (seedCall reboundEncodeDisplacement) (run publicKeyEncodeArgs parent)) ∧
      PublicAccess base auth parent publicKeyEncodeArgs ∧
      SeedCallPlacement publicKeyImage base auth (run publicKeyEncodeArgs parent) 61 reboundEncodeDisplacement ∧
      Replay windows base auth parent
        (observeScalarCode publicKeyEncodeArgs parent ++
          [((run publicKeyEncodeArgs parent).rip, seedCall reboundEncodeDisplacement, seedCallAccess (run publicKeyEncodeArgs parent))])
        (step (seedCall reboundEncodeDisplacement) (run publicKeyEncodeArgs parent)) := by
  let prepared := run publicKeyEncodeArgs parent
  let called := step (seedCall reboundEncodeDisplacement) prepared
  have before := prefixRun
  have text := before.keepsText entry.text entry.code
  let cursor := publicKeyEncodeArgsCursor parent priorLive
  have preparedPC : prepared.rip = base + 61#64 := by
    rw [show prepared.rip = _ from cursor.1, priorPC, BitVec.add_assoc]
    rfl
  have args : SeedAccess publicKeyImage base auth parent publicKeyEncodeArgs :=
    fragmentPlacement_fromText (off := 53) (by decide +kernel) priorPC text entry.code
      (by exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩) cursor.2
  have actual : imageBase windows base .publicKey = base := by
    cases windows <;> simp [imageBase, x86Profile, routineExtent]
  have fetch (u : Cpu) : Crypto.X86_64.FieldReplay.fetch seedDecode publicKeyImage base u =
      routineFetch windows base .publicKey u := by
    change Crypto.X86_64.FieldReplay.fetch seedDecode publicKeyImage base u =
      Crypto.X86_64.FieldReplay.fetch seedDecode publicKeyImage (imageBase windows base .publicKey) u
    rw [actual]
  have localTrace : Replay windows base auth parent (observeScalarCode publicKeyEncodeArgs parent) prepared :=
    rootScalar (scalarAccessTrace args)
  have first := before.append localTrace
  have vals := parentEncodeArgs parent priorLive
  have atStack : prepared.regs.get .rsp - 8#64 = s.regs.get .rsp - 256#64 := by
    rw [show prepared.regs.get .rsp = _ from vals.2.2.1, priorSP, BitVec.sub_sub]
    rfl
  have branch : prepared.rip + 5#64 + reboundEncodeDisplacement = base + 4688#64 := by
    rw [preparedPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have canonicalTarget : canonical (prepared.rip + 5#64 + reboundEncodeDisplacement) = true := by
    rw [branch]
    simpa only [BitVec.add_zero] using (code.code 0 (by decide +kernel)).1
  have site : SeedCallPlacement publicKeyImage base auth prepared 61 reboundEncodeDisplacement := by
    refine ⟨preparedPC, first.keepsText entry.text entry.code, cursor.2, ⟨?_, ?_⟩, canonicalTarget⟩
    · rintro p ⟨j, fit, eq⟩
      change j < 5 at fit
      subst p
      rw [preparedPC, BitVec.add_assoc, ← BitVec.ofNat_add]
      have complete : 66 < Crypto.Keccak256.byteLength publicKeyImage := by decide +kernel
      exact entry.code.code _ (by omega)
    · intro event seen p region
      unfold seedCallAccess at seen
      rw [List.mem_singleton] at seen
      subst event
      obtain ⟨j, fit, eq⟩ := region
      change j < 8 at fit
      subst p
      rw [atStack]
      exact entry.stack j (by omega)
  have native := machineSeedCall_replays seedDecode publicKeyImage base auth prepared 61 reboundEncodeDisplacement
    (by decide) (by decide +kernel) site
  have jump : Replay windows base auth prepared
      [(prepared.rip, seedCall reboundEncodeDisplacement, seedCallAccess prepared)] called :=
    .step .publicKey ((fetch prepared).symm.trans native.fetched) (.direct _ native.live) native.grant (.nil _)
  have full := first.append jump
  have freshImage : loaded encodeImage (base + 4688#64) called := full.keepsText encoding code
  have callValues := call_operands prepared reboundEncodeDisplacement site.live site.canonical
  have source : called.regs.get .rsi = s.regs.get .rsp - 184#64 := by
    rw [show called.regs.get .rsi = _ from callValues.2.1, show prepared.regs.get .rsi = _ from vals.2.1, priorSP, BitVec.sub_eq_add_neg,
      BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have ret : called.mem.readSize .q (called.regs.get .rsp) = base + 66#64 := by
    rw [show called.mem.readSize .q (called.regs.get .rsp) = _ from native.returnWord, preparedPC, BitVec.add_assoc]
    rfl
  exact ⟨⟨freshImage, native.pc.trans branch, native.stack.trans atStack,
    callValues.1.trans (vals.1.trans priorDst), source, ret, native.live⟩, args, site, localTrace.append jump⟩

end Crypto.Ed25519.PublicKey.X86_64.Rebound
