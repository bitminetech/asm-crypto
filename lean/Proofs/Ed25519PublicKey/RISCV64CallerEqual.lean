import Proofs.Ed25519PublicKey.RISCV64CallerTraceStages
import Proofs.Ed25519PublicKey.RISCV64CallerExpansionRootComposition
import Proofs.Ed25519PublicKey.RISCV64CallerPointRootFrame
import Proofs.Ed25519PublicKey.RISCV64CallerEncodeRootFrame
import Proofs.Ed25519PublicKey.RISCV64PublicKeyMatchedResult

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (PublicFlow savedBase reservedStack)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.SHA512Block.RISCV64 (wordOffset)

attribute [local irreducible] publicKeySaved publicKeyExpanded publicKeyMultiplied publicKeyEncoded
  publicKeyExpandEntry publicKeyMultiplyEntry publicKeyEncodeEntry encodePowerEntry

set_option maxRecDepth 8192 in
private theorem rootSaveChain (s : CPU)
    (expansion : ∀ i : Fin 13, ∀ j : Fin 8, let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
      (publicKeyExpanded s).mem.cells p = (publicKeySaved s).mem.cells p)
    (multiply : ∀ i : Fin 13, ∀ j : Fin 8, let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
      (publicKeyMultiplied s).mem.cells p = (publicKeyExpanded s).mem.cells p)
    (encode : ∀ i : Fin 13, ∀ j : Fin 8, let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
      (publicKeyEncoded s).mem.cells p = (publicKeyMultiplied s).mem.cells p) :
    ∀ i : Fin 13, let p := savedBase s + wordOffset i.val
      (publicKeyEncoded s).mem.read64 p = (publicKeySaved s).mem.read64 p := by
  intro i
  let p := savedBase s + wordOffset i.val
  have kept (j : Fin 8) :
      (publicKeyEncoded s).mem.cells (p + BitVec.ofNat 64 j.val) =
        (publicKeySaved s).mem.cells (p + BitVec.ofNat 64 j.val) :=
    (encode i j).trans ((multiply i j).trans (expansion i j))
  exact read64_eq_of_cells p kept

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem publicKeyCaller_tracePlacement {s : CPU} {seed : Vector UInt8 32}
    (entry : PublicKeyCallerMemory s)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (linkAligned : (s.reg 1#5).toNat % 2 = 0) :
    Nonempty (PublicKeyTracePlacement s seed) := by
  obtain ⟨early⟩ := callerPublicKeyEarly entry bytes
  obtain ⟨late⟩ := callerPublicKeyLate entry early
  have callAligned : ((publicKeyMultiplyEntry s).reg 1#5).toNat % 2 = 0 := by
    rw [publicKey_multiplyLink s early.expanded.returns]
    exact forwardEven s.pc 54 entry.init.expand.entry.pcEven (by decide)
  have mulFrame := publicKey_mulSavedReturn s early.snapshot early.rounds callAligned
  let enc := publicKeyEncodeEntry s
  have powerGeometry := encoderPowerGeometry enc late.layout (encoderOperands_fromFlow enc late.layout) late.geometry.point
  have powFrame := encodePower_frame enc late.dispatch.memory.even powerGeometry
  have cells := rootSaveChain s (callerExpansion_keepsRootSaveCells entry.init entry.geometry bytes early.wrapper)
    (callerPointMultiply_keepsRootSaveCells s early.snapshot early.rounds early.expanded)
    (callerEncoder_keepsRootSaveCells s late.dispatch entry.geometry late.layout late.powerEven late.xEven late.yEven)
  have stack : (publicKeyEncoded s).reg 2#5 = reservedStack s 192 := late.abi.stack.trans late.dispatch.stack
  have frame := publicKeyFrameAtReturn_of_preservation s stack linkAligned cells
  exact ⟨⟨late.placement, late.operands, early.expanded, mulFrame, powFrame, late.abi.returns, frame⟩⟩

set_option maxRecDepth 8192 in
theorem publicKey_equalFromLinkedCaller {s t : CPU} {seedS seedT : Vector UInt8 32}
    (ss : PublicKeyCallerMemory s) (st : PublicKeyCallerMemory t)
    (bytesS : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seedS[j.val].toBitVec)
    (bytesT : ∀ j : Fin 32, t.mem.read8 (t.reg 10#5 + BitVec.ofNat 64 j.val) = seedT[j.val].toBitVec)
    (linkS : (s.reg 1#5).toNat % 2 = 0) (linkT : (t.reg 1#5).toNat % 2 = 0)
    (envS : MemorySchedule (publicKeyScope s).protected) (envT : MemorySchedule (publicKeyScope t).protected)
    (m n : Machine) (boardS : ScalarBoard m) (boardT : ScalarBoard n)
    (stateS : StateAgrees m s) (stateT : StateAgrees n t)
    (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ events nextS nextT outS outT,
      (OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses envS 0 m s events nextS outS ∧
        StateAgrees nextS outS ∧ SystemRegistersAgree m nextS ∧ ScheduledPublicKeyResult s outS seedS) ∧
      (OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses envT 0 n t events nextT outT ∧
        StateAgrees nextT outT ∧ SystemRegistersAgree n nextT ∧ ScheduledPublicKeyResult t outT seedT) := by
  obtain ⟨ps⟩ := publicKeyCaller_tracePlacement ss bytesS linkS
  obtain ⟨pt⟩ := publicKeyCaller_tracePlacement st bytesT linkT
  exact publicKey_scheduledMatchedResult ps pt ss.geometry st.geometry ss.rights st.rights envS envT
    m n boardS boardT stateS stateT same

end Crypto.Ed25519.PublicKey.RISCV64
