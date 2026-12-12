import Proofs.Ed25519PublicKey.ARM64QualifiedTransitions
import Proofs.Ed25519PublicKey.ARM64RootABI

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_read)
open Crypto.HMACSHA256 (stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (savedRegister)

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

private theorem returnABI_transfer {s serial out : State} (claim : PublicKeyABI s serial)
    (projection : CPUProjection serial = CPUProjection out) : PublicKeyABI s out := by
  have reg (r : Reg) : out.readReg64 r = serial.readReg64 r := by
    rw [← projection_read64 out, ← projection, projection_read64]
  exact ⟨(congrArg State.sp projection).symm.trans claim.stack,
    (congrArg State.pc projection).symm.trans claim.link,
    fun i => (reg (savedRegister i.val)).trans (claim.regs i),
    (reg .x0).trans claim.status, (congrArg State.status projection).symm.trans claim.live⟩

attribute [local irreducible] markPublicKeyResult publicKeyRestore

theorem scheduledReturn {profile base s encoded}
    (layout : Layout profile base s) (liveRoot : s.status = .Running)
    (ready : Dispatch base 76 encoded) (env : BorrowEnvironment (scope profile base s) (fun _ => True))
    (tick : Nat) (frameReady : PublicKeySavedFrame s (markPublicKeyResult encoded)) :
    ∃ out events, Scheduled env tick encoded events out ∧ PublicKeyABI s out ∧
      ∀ event ∈ events, CallAccess (scope profile base s) (observedAccessEvent event) := by
  let clipped := view (scope profile base s) encoded
  let marked := markPublicKeyResult clipped
  have decodedMark : Crypto.Poly1305.ARM64.checkStraightLine program 76 statusCode = true := by decide +kernel
  have decodedReturn : Crypto.Poly1305.ARM64.checkStraightLine program 80 restore = true := by decide +kernel
  have clippedCode : (program base).CodeLoaded clipped.mem := wrapperView ready.text
  have sameSP : marked.sp = (markPublicKeyResult encoded).sp := by
    unfold marked markPublicKeyResult publicKeyStatusCode
    rfl
  have sameMemory : marked.mem = restrictMem (scope profile base s) (markPublicKeyResult encoded).mem := by
    unfold marked markPublicKeyResult publicKeyStatusCode
    rfl
  have clippedFrame : PublicKeySavedFrame s marked := by
    refine ⟨sameSP.trans frameReady.stack, ?_, ?_, ?_⟩
    · rw [sameSP]
      exact frameReady.aligned
    · intro i
      rw [sameSP, sameMemory]
      apply Eq.trans (restricted_read ?_) (frameReady.readable i)
      intro j inside
      have top : (markPublicKeyResult encoded).sp + 192#64 = s.sp - 96#64 := by
        rw [frameReady.stack]
        bv_omega
      rw [top]
      exact .inr (.inl (sliceInside layout (by decide : 1408 + 96 ≤ 1504) _
        (savedSlot_member layout i ⟨j, inside⟩)))
    · intro i
      rw [sameSP, sameMemory, restricted_read64]
      exact frameReady.slots i
  have markAlive : marked.status = .Running := by
    unfold marked markPublicKeyResult publicKeyStatusCode
    exact ready.alive
  have abi := epilogueABI s clipped (ready.alive.trans liveRoot.symm) clippedFrame
  have outAlive : (runDecoded publicKeyRestore marked).status = .Running := abi.1.live.trans liveRoot
  have markEq : runDecoded statusCode clipped = marked := by unfold marked markPublicKeyResult; rfl
  have retEq : restore = publicKeyRestore := by unfold restore publicKeyRestore; rfl
  obtain ⟨_, rawMark⟩ := fragment (s := clipped) decodedMark ready.pc clippedCode
    (markEq.symm ▸ markAlive)
  have markPath := markEq ▸ rawMark
  have markedPC : marked.pc = base + BitVec.ofNat 64 80 := by
    unfold marked markPublicKeyResult publicKeyStatusCode
    change encoded.pc + 4#64 = _
    rw [ready.pc]
    bv_omega
  obtain ⟨_, suffix⟩ := fragment (s := marked) decodedReturn markedPC (markPath.keeps_code clippedCode) (retEq.symm ▸ outAlive)
  obtain ⟨out, scheduled, cpu, _, _, owned⟩ := scheduleWrapper (tick := tick) (markPath.append suffix) env
  exact ⟨out, _, scheduled, returnABI_transfer (retEq.symm ▸ abi.1) cpu, owned⟩

end Crypto.Ed25519.PublicKey.ARM64.Qualified
