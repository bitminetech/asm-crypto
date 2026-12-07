import Proofs.Ed25519PublicKey.RISCV64EntryAdmission
import Proofs.Ed25519PublicKey.RISCV64ReboundRootPoint

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg Access Instruction)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op execute publicPath public_path PublicFlow decodeChunk checkFragment)
open Crypto.SHA512Block.RISCV64 (SegmentAccess scalar)

private def publicSaveInputs : List Reg := [0, 2, 10, 11]
private def publicSaveOutputs := (publicPath publicKeySaveCode publicSaveInputs).getD []
private def publicExpandOutputs := (publicPath publicKeyExpandCall publicSaveOutputs).getD []

private theorem saveFlow : publicPath publicKeySaveCode publicSaveInputs = some publicSaveOutputs := by decide +kernel
private theorem expandFlow : publicPath publicKeyExpandCall publicSaveOutputs = some publicExpandOutputs := by decide +kernel

theorem reboundRootLink (s : CPU) : (publicKeyExpandEntry s).reg 1#5 = (publicKeySaved s).pc + 10#64 := by
  simp (config := {decide := true}) [publicKeyExpandEntry, execute, publicKeyExpandCall, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem reboundRootExpandEntry_matched {s t : CPU} {a b : BorrowScope}
    (ps : PublicKeyEntryMemory s) (pt : PublicKeyEntryMemory t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (publicKeyExpandEntry s) ∧
      BorrowedSailTrace b.protected t es (publicKeyExpandEntry t) ∧
      PublicFlow [0, 1, 2, 8, 10, 11] (publicKeyExpandEntry s) (publicKeyExpandEntry t) ∧ es.length ≤ 128 := by
  obtain ⟨_, saveS, saveT, saved, c0⟩ := borrowedSegment_matchedPublic_count (publicKeySave_fromEntry s ps) (publicKeySave_fromEntry t pt) rs rt
    (by decide +kernel) (by decide +kernel) publicKeySave_decode saveFlow same
  obtain ⟨_, callS, callT, entered, c1⟩ := borrowedSegment_matchedPublic_count (publicKeyExpandCall_fromEntry s ps) (publicKeyExpandCall_fromEntry t pt)
    (rs.preserved saveS.permissions) (rt.preserved saveT.permissions)
    (by decide +kernel) (by decide +kernel) publicKeyExpand_decode expandFlow saved
  have subset : ∀ r : Reg, r ∈ [0, 2, 8, 10, 11] → r ∈ publicExpandOutputs := by decide +kernel
  refine ⟨_, saveS.append callS, saveT.append callT, ⟨entered.pc, ?_⟩, ?_⟩
  rotate_left
  · simp only [List.length_append, c0, c1]
    decide +kernel
  intro r member
  by_cases link : r = 1#5
  · subst r
    exact (reboundRootLink s).trans ((congrArg (· + 10#64) saved.pc).trans (reboundRootLink t).symm)
  · exact entered.regs r (subset r (by simpa [link] using member))

end Crypto.Ed25519.PublicKey.RISCV64
