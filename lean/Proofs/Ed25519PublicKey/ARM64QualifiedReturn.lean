import Proofs.Ed25519PublicKey.ARM64QualifiedTransitions
import Proofs.Ed25519PublicKey.ARM64RootABI

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_read)
open Crypto.HMACSHA256 (stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (savedRegister decodedEvents)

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

private theorem returnsNoWrite (s : State) (event : InstructionObservation)
    (present : event ∈ (decodedEvents statusCode s ++ decodedEvents restore (runDecoded statusCode s)))
    (p : Word) : ¬(observedAccessEvent event).writes p := by
  simp only [statusCode, restore, Crypto.Poly1305.ARM64.callerLeave, Crypto.HMACSHA256.ARM64.restoreCode,
    decodedEvents, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rintro ⟨a, seen, written, _, _, _⟩
  all_goals simp [instructionObservation, dataAccesses] at seen
  all_goals rcases seen with rfl | rfl <;> simp at written

theorem scheduledReturn {profile base s encoded}
    (layout : Layout profile base s) (liveRoot : s.status = .Running)
    (ready : Dispatch base 76 encoded) (env : BorrowEnvironment (scope profile base s) (fun _ => True))
    (tick : Nat) (frameReady : PublicKeySavedFrame s (markPublicKeyResult encoded)) :
    ∃ out events, Scheduled env tick encoded events out ∧ PublicKeyABI s out ∧ events.length = 9 ∧
      (∀ p, (scope profile base s).protected p → out.mem.cells p = encoded.mem.cells p) ∧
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
  have markPath := fragment_exact (s := clipped) decodedMark ready.pc clippedCode (markEq.symm ▸ markAlive)
  have markLoaded : (program base).CodeLoaded marked.mem := markEq ▸ markPath.keeps_code clippedCode
  have markedPC : marked.pc = base + BitVec.ofNat 64 80 := by
    unfold marked markPublicKeyResult publicKeyStatusCode
    change encoded.pc + 4#64 = _
    rw [ready.pc]
    bv_omega
  have suffix := fragment_exact (s := marked) decodedReturn markedPC markLoaded (retEq.symm ▸ outAlive)
  have combined := markPath.append (markEq.symm ▸ suffix)
  obtain ⟨out, scheduled, cpu, _, _, owned⟩ := scheduleWrapper (tick := tick) combined env
  refine ⟨out, _, scheduled, returnABI_transfer (markEq.symm ▸ retEq.symm ▸ abi.1) cpu, ?_, ?_, owned⟩
  · rw [List.length_append]
    rfl
  · intro p held
    apply scheduled.keepsCells p held
    intro event seen
    exact returnsNoWrite clipped event seen p

end Crypto.Ed25519.PublicKey.ARM64.Qualified
