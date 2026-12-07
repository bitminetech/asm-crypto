import Proofs.Ed25519PublicKey.X86ReboundLate
import Proofs.Ed25519PublicKey.X86CallerPointOuterFrame
import Proofs.Ed25519PublicKey.X86CallerEncodeOuterFrame

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (address_delta address_reconstruct caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (savedBase store64_outside)
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.SHA512Block.X86_64 (seedCall)

theorem reboundSavedSlot (s : Cpu) (j : Nat) :
    savedBase s + BitVec.ofNat 64 j = rootPointStackFloor s + BitVec.ofNat 64 (1368 + j) := by
  have p : savedBase s = rootPointStackFloor s + 1368#64 := by
    simp only [savedBase, rootPointStackFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [p, BitVec.add_assoc, ← show BitVec.ofNat 64 1368 = 1368#64 from rfl, ← BitVec.ofNat_add]

private theorem reboundPointFrameGap {root called : Cpu}
    (stack : called.regs.get .rsp = root.regs.get .rsp - 256#64) (i : Fin 48) :
    1360 ≤ (savedBase root + BitVec.ofNat 64 i.val - pointCallerFloor called).toNat := by
  have same : pointCallerFloor called = rootPointStackFloor root := by
    rw [pointCallerFloor, stack, BitVec.sub_sub]
    rfl
  rw [same, reboundSavedSlot, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  omega

private theorem pointFrameKept {windows base auth root expanded seed}
    (m : PointMulCallerMemory windows base auth (pointCallEntry expanded))
    (view : PointCallResult base root expanded seed) (i : Fin 48) :
    (reboundPointDone expanded).mem.read (savedBase root + BitVec.ofNat 64 i.val) =
      (publicSaved root).mem.read (savedBase root + BitVec.ofNat 64 i.val) :=
  (callerPointMul_keepsOuter m _ (reboundPointFrameGap view.stack i)).trans (view.frame i)

private theorem reboundCallKeepsSaved {windows base auth root parent}
    (pc : parent.rip = base + 53#64)
    (sp : parent.regs.get .rsp = root.regs.get .rsp - 248#64)
    (live : parent.ms = none)
    (res : RootEncoderResources windows base auth root) (i : Fin 48) :
    (step (seedCall reboundEncodeDisplacement) (run publicKeyEncodeArgs parent)).mem.read (savedBase root + BitVec.ofNat 64 i.val) =
      parent.mem.read (savedBase root + BitVec.ofNat 64 i.val) := by
  let called := step (seedCall reboundEncodeDisplacement) (run publicKeyEncodeArgs parent)
  let p := savedBase root + BitVec.ofNat 64 i.val
  have code := (rootEncoderOffset windows base).symm ▸ res.images.code
  have physical := reboundEncoder_callMemory (called := called) rfl pc live code
  have align : savedBase root = root.regs.get .rsp - 256#64 + 208#64 := by
    simp only [savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have before : parent.regs.get .rsp - 8#64 = root.regs.get .rsp - 256#64 := by
    rw [sp, BitVec.sub_sub]; rfl
  have gap : 8 ≤ (p - (parent.regs.get .rsp - 8#64)).toNat := by
    rw [before]
    change 8 ≤ (savedBase root + BitVec.ofNat 64 i.val - (root.regs.get .rsp - 256#64)).toNat
    rw [align, BitVec.add_assoc, address_delta]
    exact (show ∀ j : Fin 48, 8 ≤ (208#64 + BitVec.ofNat 64 j.val).toNat by decide +kernel) i
  exact (congrArg (fun m : Mem => m.read p) physical).trans (store64_outside _ _ _ _ gap)

private theorem savedOutsideOutput {windows base auth root called}
    (geometry : CallerGeometry (x86Profile windows) base (root.regs.get .rsp) (root.regs.get .rdi) (root.regs.get .rsi))
    (dispatch : ReboundEncodeDispatch windows base auth root called) (i : Fin 48) :
    32 ≤ (savedBase root + BitVec.ofNat 64 i.val - called.regs.get .rdi).toNat := by
  let p := savedBase root + BitVec.ofNat 64 i.val
  rw [dispatch.out]
  change 32 ≤ (p - root.regs.get .rsi).toNat
  by_contra! near
  have atStack : p = (stackAllocation (x86Profile windows) (root.regs.get .rsp)).base +
      BitVec.ofNat 64 (1368 + i.val) := by
    rw [x86StackFloor]
    exact reboundSavedSlot root i.val
  have onStack : (stackAllocation (x86Profile windows) (root.regs.get .rsp)).Contains p := by
    rw [atStack]
    exact caller_region_contains_offset _ geometry.stackValid _
      (by rw [x86StackLength]; have := i.isLt; omega)
  have inOutput := caller_region_contains_offset _ geometry.outputValid _ near
  have eq := address_reconstruct (root.regs.get .rsi) p
  exact geometry.stackOutput p ⟨onStack, eq ▸ inOutput⟩

set_option maxRecDepth 8192 in
private theorem encoderKeepsSaved {windows base auth root call}
    (r : LateResources windows base auth root) (entry : PublicKeyEntryMemory base auth root)
    (dispatch : ReboundEncodeDispatch windows base auth root call)
    (toEncoder : LinkedPath windows base auth root call) (i : Fin 48) :
    (encodeReturned (imageBase windows base .pointEncode) call).mem.read (savedBase root + BitVec.ofNat 64 i.val) =
      call.mem.read (savedBase root + BitVec.ofNat 64 i.val) := by
  let p := savedBase root + BitVec.ofNat 64 i.val
  have floor : encoderCallerFloor call = root.regs.get .rsp - 616#64 := by
    rw [encoderCallerFloor, callerStack, dispatch.stack, BitVec.sub_sub, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have outer : 360 ≤ (p - encoderCallerFloor call).toNat := by
    have shape : savedBase root = root.regs.get .rsp - 616#64 + 568#64 := by
      simp only [savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    change 360 ≤ (savedBase root + BitVec.ofNat 64 i.val - encoderCallerFloor call).toNat
    rw [floor, shape, BitVec.add_assoc, address_delta]
    exact (show ∀ j : Fin 48, 360 ≤ (568#64 + BitVec.ofNat 64 j.val).toNat by decide +kernel) i
  have start := rootEncoder_startMemory r.encoder dispatch toEncoder dispatch.active
  have table := rootEncoder_table r.encoder r.geometry r.rights dispatch toEncoder
  have dest : FieldWriteBytes auth (call.regs.get .rdi) 32 := dispatch.out.symm ▸ r.encoder.output
  have link : canonical (call.mem.readSize .q (call.regs.get .rsp)) = true := by
    rw [show call.mem.readSize .q (call.regs.get .rsp) = _ from dispatch.link]
    exact (entry.code.code 66 (by decide +kernel)).1
  have encoded := callerEncoder_keepsOuter start table dest (rootEncoder_outputSeparate r.geometry dispatch)
    link p outer (savedOutsideOutput r.geometry dispatch i)
  exact encoded

attribute [local irreducible] mulReturned encodeReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem reboundLate_keepsSaved {windows base auth root expanded seed es}
    (r : LateResources windows base auth root) (entry : PublicKeyEntryMemory base auth root)
    (view : PointCallResult base root expanded seed)
    (native : ReboundPointReference windows base auth root expanded seed)
    (prior : Replay windows base auth root es (pointCallEntry expanded))
    (dispatch : ReboundEncodeDispatch windows base auth root (reboundEncoderEntry expanded))
    (toEncoder : LinkedPath windows base auth root (reboundEncoderEntry expanded)) (i : Fin 48) :
    (reboundEncoderDone windows base expanded).mem.read (savedBase root + BitVec.ofNat 64 i.val) =
      (publicSaved root).mem.read (savedBase root + BitVec.ofNat 64 i.val) := by
  let call := reboundEncoderEntry expanded
  let p := savedBase root + BitVec.ofNat 64 i.val
  have point := pointFrameKept (reboundPointAdmission r.pointMemory entry view prior) view i
  have pushed := reboundCallKeepsSaved (native.full.linkedReturn.trans view.link)
    (reboundLate_pointStack view native) native.full.live r.encoder i
  have encoded := encoderKeepsSaved r entry dispatch toEncoder i
  exact encoded.trans (pushed.trans point)

end Crypto.Ed25519.PublicKey.X86_64.Rebound
