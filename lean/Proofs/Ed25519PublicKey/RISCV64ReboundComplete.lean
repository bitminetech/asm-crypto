import Proofs.Ed25519PublicKey.RISCV64ReboundRootSaved
import Proofs.Ed25519PublicKey.RISCV64ReboundRootReturn

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_zero)
open Crypto.Poly1305.RISCV64 (reservedStack PublicFlow execute)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Baseline (BorrowScope)
open Crypto.Ed25519.PublicKey (reference)

def reboundReturned (expanded : CPU) := execute publicKeyReturnCode (reboundEncoded expanded)

structure ReboundResult (s out : CPU) (seed : Vector UInt8 32) : Prop where
  output : fieldAt out (s.reg 11#5) = reference seed
  abi : PointCoreABI s out
  status : out.reg 10#5 = 0#64

private theorem rootEpilogueMemory {s out : CPU} {scope : BorrowScope}
    (entry : PublicKeyEntryMemory s) (frame : PointByteArea s (s.reg 2#5 - 1664#64) 1664)
    (ran : BorrowedPhase scope.protected s out) (cursor : out.pc = s.pc + 62#64)
    (stack : out.reg 2#5 = reservedStack s 192) :
    Crypto.SHA512Block.RISCV64.SegmentAccess publicKeyReturnImage publicKeyReturnCode out (execute publicKeyReturnCode out) := by
  let floor := s.reg 2#5 - 1664#64
  obtain ⟨_, path⟩ := ran
  have source : CallerText publicKeyInstructions s.pc 96 s :=
    ⟨entry.text, entry.textRAM, entry.executable, by decide +kernel⟩
  have position : out.reg 2#5 + 192#64 = floor + BitVec.ofNat 64 1552 := by
    rw [stack, reservedStack]
    simp only [floor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have save : PointByteArea out (out.reg 2#5 + 192#64) 104 := by
    rw [position]
    exact (frame.slice 1552 104 (by decide) (by decide) (by decide)).copy path.permissions path.keepsRead
  exact callerPublicKeyReturn_fromMemory (source.native path) cursor entry.pcEven save

private theorem extendResult {s encoded : CPU} {seed : Vector UInt8 32}
    (output : fieldAt encoded (s.reg 11#5) = reference seed)
    (stack : encoded.reg 2#5 = reservedStack s 192)
    (saved : SavedCallerReturn s encoded) :
    ReboundResult s (execute publicKeyReturnCode encoded) seed := by
  obtain ⟨abi, status, memory⟩ := reboundRootReturn_abi s encoded stack saved
  have kept := fieldAt_agrees encoded (execute publicKeyReturnCode encoded) (s.reg 11#5)
    (fun j => congrArg (fun (m : Arm64.Memory) => m.cells (s.reg 11#5 + BitVec.ofNat 64 j.val)) memory)
  exact ⟨kept.trans output, abi, status⟩

private theorem publicRestoreInput {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    PublicFlow [0, 2] s t := by
  refine ⟨pc, ?_⟩
  intro r seen
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at seen
  rcases seen with rfl | rfl
  · exact (reg_zero s).trans (reg_zero t).symm
  · exact sp

private theorem encoderInputPublic {s t : CPU} (h : PublicFlow [0, 1, 2, 10, 11] s t) :
    PublicFlow [0, 2, 10, 11] s t := by
  refine ⟨h.pc, fun r has => h.regs r ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at has ⊢
  tauto

attribute [local irreducible] mulReturned encodeReturned reboundEncodeEntry

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem reboundPublicKey_matched {s t : CPU} {seedS seedT : Vector UInt8 32} {shaBase : Addr} {scope : BorrowScope}
    (a : ReboundLateResources s) (b : ReboundLateResources t)
    (ls : ScopedPermissions scope s.mem) (rs : ScopedPermissions scope t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t)
    (expS : ReboundExpandEntry (s.pc + 880#64) shaBase scope (publicKeyExpandEntry s) seedS)
    (expT : ReboundExpandEntry (s.pc + 880#64) shaBase scope (publicKeyExpandEntry t) seedT)
    (inS : ExpandSeedPlacement (expandSave (publicKeyExpandEntry s)) seedS)
    (inT : ExpandSeedPlacement (expandSave (publicKeyExpandEntry t)) seedT)
    (returnS : (s.reg 1#5).toNat % 2 = 0) (returnT : (t.reg 1#5).toNat % 2 = 0) :
    ∃ events xs xt,
      BorrowedSailTrace scope.protected s events (reboundReturned xs) ∧
      BorrowedSailTrace scope.protected t events (reboundReturned xt) ∧
      ReboundResult s (reboundReturned xs) seedS ∧ ReboundResult t (reboundReturned xt) seedT ∧
      events.length ≤ 80000000 := by
  obtain ⟨_, xs, xt, prefixS, prefixT, left, right, visible, countHead⟩ :=
    reboundRootThroughPoint_matched a.entry b.entry ls rs rfl same expS expT inS inT
  have l := reboundLate_point a left ls ⟨_, prefixS⟩
  have r := reboundLate_point b right rs ⟨_, prefixT⟩
  obtain ⟨_, mulS, mulT, countPoint⟩ :=
    reboundPointTrace_matched l.run r.run ls rs ⟨_, prefixS⟩ ⟨_, prefixT⟩ visible
  have matrixS := prefixS.append mulS
  have matrixT := prefixT.append mulT
  obtain ⟨_, callS, callT, entered, countCall⟩ :=
    reboundLate_encodeCall a b l r ls rs same.pc (same.regs 2#5 (by decide)) (same.regs 11#5 (by decide))
  have encoderS := matrixS.append callS
  have encoderT := matrixT.append callT
  obtain ⟨es⟩ := reboundLate_encoder a l ls ⟨_, encoderS⟩
  obtain ⟨et⟩ := reboundLate_encoder b r rs ⟨_, encoderT⟩
  have encoderPublic := encoderInputPublic entered
  obtain ⟨_, dataS, dataT, dataCount⟩ := reboundEncoderTrace_matched es.proof et.proof
    (ls.preserved encoderS.permissions) (rs.preserved encoderT.permissions) encoderPublic
  have throughS := encoderS.append dataS
  have throughT := encoderT.append dataT
  have readyS := es.proof.abi.returns.trans l.encoding.link
  have readyT := et.proof.abi.returns.trans r.encoding.link
  have stackS := es.proof.abi.stack.trans l.encoding.stack
  have stackT := et.proof.abi.stack.trans r.encoding.stack
  have tailS := rootEpilogueMemory a.entry a.frame ⟨_, throughS⟩ readyS stackS
  have tailT := rootEpilogueMemory b.entry b.frame ⟨_, throughT⟩ readyT stackT
  have rel := publicRestoreInput
    (readyS.trans ((congrArg (· + 62#64) same.pc).trans readyT.symm))
    (stackS.trans ((congrArg (fun sp : Addr => sp - 304#64) (same.regs 2#5 (by decide))).trans stackT.symm))
  obtain ⟨_, outS, outT, cTail⟩ := reboundRootReturn_matched tailS tailT
    (ls.preserved throughS.permissions) (rs.preserved throughT.permissions) rel
  have savedS := reboundRoot_saved a l left es.run returnS
  have savedT := reboundRoot_saved b r right et.run returnT
  exact ⟨_, xs, xt, throughS.append outS, throughT.append outT, extendResult es.answer stackS savedS,
    extendResult et.answer stackT savedT, by simp only [List.length_append]; omega⟩

end Crypto.Ed25519.PublicKey.RISCV64
