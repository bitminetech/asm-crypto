import Proofs.Ed25519PublicKey.RISCV64ScheduledLocalResult
import Proofs.Ed25519PublicKey.RISCV64PublicKeyBoundaryTrace
import Proofs.Ed25519PublicKey.RISCV64PointMulPublicTrace
import Proofs.Ed25519PublicKey.RISCV64EncodePublicTrace

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (PublicFlow reservedStack)

private theorem sameStack {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    PublicFlow [0, 2] s t := by
  refine ⟨pc, ?_⟩
  intro r present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact sp

private theorem encodeInputFlow {s t : CPU} (known : PublicFlow [0, 1, 2, 10, 11] s t) :
    PublicFlow [0, 2, 10, 11] s t :=
  ⟨known.pc, fun r h => known.regs r ((by decide +kernel : ∀ r : Reg, r ∈ [0, 2, 10, 11] → r ∈ [0, 1, 2, 10, 11]) r h)⟩

def publicKeyInstructionBound : Nat := 70000000

set_option maxRecDepth 8192 in
theorem publicKey_nativeTraceFromExpansion {s t : CPU} {seedS seedT : Vector UInt8 32}
    (ps : PublicKeyPlacement s) (pt : PublicKeyPlacement t)
    (ms : PublicKeyReadPlacement s seedS) (mt : PublicKeyReadPlacement t seedT)
    (rs : ScopedPermissions (publicKeyScope s) s.mem) (rt : ScopedPermissions (publicKeyScope t) t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t)
    (expandABI_s : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s))
    (expandABI_t : PointCoreABI (publicKeyExpandEntry t) (publicKeyExpanded t))
    (mulFrame_s : SavedCallerReturn (publicKeyMultiplyEntry s) (mulCopied (publicKeyMultiplyEntry s)))
    (mulFrame_t : SavedCallerReturn (publicKeyMultiplyEntry t) (mulCopied (publicKeyMultiplyEntry t)))
    (powerFrame_s : SavedCallerReturn (encodePowerEntry (publicKeyEncodeEntry s)) (powerCopied (encodePowerEntry (publicKeyEncodeEntry s))))
    (powerFrame_t : SavedCallerReturn (encodePowerEntry (publicKeyEncodeEntry t)) (powerCopied (encodePowerEntry (publicKeyEncodeEntry t))))
    (encodedPC_s : (publicKeyEncoded s).pc = (publicKeyEncodeEntry s).reg 1#5)
    (encodedPC_t : (publicKeyEncoded t).pc = (publicKeyEncodeEntry t).reg 1#5)
    (frame_s : PublicKeyFrameAtReturn s) (frame_t : PublicKeyFrameAtReturn t)
    (expansion : ∀ (rightsS : ScopedPermissions (publicKeyScope s) (publicKeyExpandEntry s).mem)
                   (rightsT : ScopedPermissions (publicKeyScope t) (publicKeyExpandEntry t).mem),
       PublicFlow [0, 1, 2, 8, 10, 11] (publicKeyExpandEntry s) (publicKeyExpandEntry t) →
       ∃ es, BorrowedSailTrace (publicKeyScope s).protected (publicKeyExpandEntry s) es (publicKeyExpanded s) ∧
         BorrowedSailTrace (publicKeyScope t).protected (publicKeyExpandEntry t) es (publicKeyExpanded t) ∧ es.length ≤ 70656) :
    ∃ es, BorrowedSailTrace (publicKeyScope s).protected s es (publicKeyReturned s) ∧
      BorrowedSailTrace (publicKeyScope t).protected t es (publicKeyReturned t) ∧ es.length ≤ publicKeyInstructionBound := by
  obtain ⟨_, enterS, enterT, expandedArgs, c0⟩ := publicKey_expandCall_sailTracePublic_count ps pt rs rt same
  obtain ⟨_, expandS, expandT, c1⟩ := expansion (rs.preserved enterS.permissions) (rt.preserved enterT.permissions) expandedArgs
  have beforeMulS := enterS.append expandS
  have beforeMulT := enterT.append expandT
  have expPC := expandABI_s.returns.trans ((expandedArgs.regs 1#5 (by decide)).trans expandABI_t.returns.symm)
  have expSP := expandABI_s.stack.trans ((expandedArgs.regs 2#5 (by decide)).trans expandABI_t.stack.symm)
  obtain ⟨_, mulCallS, mulCallT, mulArgs, c2⟩ := publicKey_multiplyCall_sailTracePublic_count ps pt
    (rs.preserved beforeMulS.permissions) (rt.preserved beforeMulT.permissions) (sameStack expPC expSP)
  have inMulS := beforeMulS.append mulCallS
  have inMulT := beforeMulT.append mulCallT
  obtain ⟨_, mulS, mulT, c3⟩ := pointMul_sailTracePublic_count ps.multiplyPath pt.multiplyPath
    (rs.preserved inMulS.permissions) (rt.preserved inMulT.permissions) mulArgs ms.operands.geometry mt.operands.geometry
  have throughMulS := inMulS.append mulS
  have throughMulT := inMulT.append mulT
  have mulABI_s := pointMulReturned_abi (publicKeyMultiplyEntry s) ms.operands.snapshot ms.operands.geometry ms.multiplyOutput mulFrame_s
  have mulABI_t := pointMulReturned_abi (publicKeyMultiplyEntry t) mt.operands.snapshot mt.operands.geometry mt.multiplyOutput mulFrame_t
  have curS := publicKey_cursors s expandABI_s mulABI_s encodedPC_s
  have curT := publicKey_cursors t expandABI_t mulABI_t encodedPC_t
  have mulPC := curS.fromMultiply.trans ((congrArg (· + 54#64) same.pc).trans curT.fromMultiply.symm)
  have mulSP := mulABI_s.stack.trans ((mulArgs.regs 2#5 (by decide)).trans mulABI_t.stack.symm)
  have mulDst := (publicKeyEncode_destination s expandABI_s mulABI_s).trans
    ((same.regs 11#5 (by decide)).trans (publicKeyEncode_destination t expandABI_t mulABI_t).symm)
  have encBefore : PublicFlow [0, 2, 8] (publicKeyMultiplied s) (publicKeyMultiplied t) := by
    refine ⟨mulPC, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact mulSP
    · exact (publicKeyEncode_callArgs s).1.symm.trans (mulDst.trans (publicKeyEncode_callArgs t).1)
  obtain ⟨_, callEncodeS, callEncodeT, encodeArgs, c4⟩ := publicKey_encodeCall_sailTracePublic_count ps pt
    (rs.preserved throughMulS.permissions) (rt.preserved throughMulT.permissions) encBefore
  have inEncodeS := throughMulS.append callEncodeS
  have inEncodeT := throughMulT.append callEncodeT
  obtain ⟨_, encodeS, encodeT, c5⟩ := encode_sailTracePublic_count ps.encodePath pt.encodePath ms.encode mt.encode
    (rs.preserved inEncodeS.permissions) (rt.preserved inEncodeT.permissions) (encodeInputFlow encodeArgs) powerFrame_s powerFrame_t
  have throughEncodeS := inEncodeS.append encodeS
  have throughEncodeT := inEncodeT.append encodeT
  have lastPC := curS.fromEncode.trans ((congrArg (· + 62#64) same.pc).trans curT.fromEncode.symm)
  have sharedSP : reservedStack s 192 = reservedStack t 192 :=
    congrArg (· - BitVec.ofNat 64 (192 + 112)) (same.regs 2#5 (by decide))
  have lastSP := frame_s.stack.trans (sharedSP.trans frame_t.stack.symm)
  obtain ⟨_, retS, retT, c6⟩ := publicKey_return_sailTracePublic_count ps pt
    (rs.preserved throughEncodeS.permissions) (rt.preserved throughEncodeT.permissions) (sameStack lastPC lastSP)
  refine ⟨_, throughEncodeS.append retS, throughEncodeT.append retT, ?_⟩
  simp only [List.length_append, publicKeyInstructionBound]
  omega

end Crypto.Ed25519.PublicKey.RISCV64
