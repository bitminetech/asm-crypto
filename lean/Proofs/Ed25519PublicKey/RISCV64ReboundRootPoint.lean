
import Proofs.Ed25519PublicKey.RISCV64PublicKeyImages
import Proofs.Ed25519PublicKey.SailEd25519PublicKeyMultiplyDecode
import Proofs.Ed25519PublicKey.RISCV64PublicSegments
import Proofs.Ed25519PublicKey.RISCV64SharedText

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Reference.SHA512Block (hashSeed)

def reboundPointCode : List Op :=
  [Crypto.Poly1305.RISCV64.scalar (.addi 10 2 64#64) 2, Crypto.Poly1305.RISCV64.scalar (.add 11 0 2) 2,
    Crypto.Poly1305.RISCV64.scalar (.auipc 12 8192#64) 4, Crypto.Poly1305.RISCV64.scalar (.addi 12 12 (-0x6fa#64)) 4, .core (.core (.jal 1#5 2702#64))]

def reboundPointEntry (s : CPU) := execute reboundPointCode s

theorem reboundPointArguments (s : CPU) :
    let call := reboundPointEntry s
    call.reg 10#5 = s.reg 2#5 + 64#64 ∧ call.reg 11#5 = s.reg 2#5 ∧
      call.reg 12#5 = s.pc + 6410#64 ∧ call.mem = s.mem ∧ call.reg 2#5 = s.reg 2#5 ∧
      call.reg 1#5 = s.pc + 16#64 ∧ call.pc = s.pc + 2714#64 := by
  simp (config := {decide := true}) [reboundPointEntry, execute, reboundPointCode, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.reg, CPU.put,
    CPU.advance, BitVec.add_assoc]

private theorem pointCheck (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < publicKeyMultiplyImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk publicKeyMultiplyImage m n := by
  apply ed25519publickeymultiplyDecodeAtStarts m profile
  rw [← Option.some.inj ed25519publickeymultiplyDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem reboundPointPlacement {base : Addr} {s : CPU}
    (text : CallerText publicKeyInstructions base 96 s)
    (pc : s.pc = base + 38#64) (even : s.pc.toNat % 2 = 0) :
    SegmentAccess publicKeyMultiplyImage reboundPointCode s (reboundPointEntry s) := by
  have full : publicKeyInstructions.take 18 ++ publicKeyMultiplyImage ++ publicKeyInstructions.drop 23 =
      publicKeyInstructions := by decide +kernel
  exact segmentFromLoadedText base (publicKeyInstructions.take 18) publicKeyMultiplyImage
    (publicKeyInstructions.drop 23) reboundPointCode pc even
    (by rw [full]; exact text.loaded) 96 text.ram text.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (by intro a h; cases h) (by intro a h; cases h)

private def pointOutputRegs := (publicPath reboundPointCode [0, 2]).getD []

theorem reboundPoint_matched {base : Addr} {s t : CPU} {borrow : BorrowScope}
    (l : CallerText publicKeyInstructions base 96 s) (r : CallerText publicKeyInstructions base 96 t)
    (ls : ScopedPermissions borrow s.mem) (rs : ScopedPermissions borrow t.mem)
    (pc : s.pc = base + 38#64) (even : s.pc.toNat % 2 = 0)
    (same : PublicFlow [0, 2] s t) :
    ∃ events, BorrowedSailTrace borrow.protected s events (reboundPointEntry s) ∧
      BorrowedSailTrace borrow.protected t events (reboundPointEntry t) ∧
      PublicFlow [0, 2, 10, 11, 12] (reboundPointEntry s) (reboundPointEntry t) ∧ events.length ≤ 128 := by
  have flow : publicPath reboundPointCode [0, 2] = some pointOutputRegs := by decide +kernel
  obtain ⟨events, a, b, visible, bound⟩ := borrowedSegment_matchedPublic_count
    (reboundPointPlacement l pc even)
    (reboundPointPlacement r (same.pc.symm.trans pc) (by rw [← same.pc]; exact even))
    ls rs (by decide +kernel) (by decide +kernel) pointCheck flow same
  have subset : ∀ r : Reg, r ∈ [0, 2, 10, 11] → r ∈ pointOutputRegs := by decide +kernel
  refine ⟨events, a, b, ⟨visible.pc, ?_⟩, by rw [bound]; decide +kernel⟩
  intro reg held
  by_cases table : reg = 12#5
  · subst reg
    exact (reboundPointArguments s).2.2.1.trans
      ((congrArg (· + 6410#64) same.pc).trans (reboundPointArguments t).2.2.1.symm)
  · exact visible.regs reg (subset reg (by simpa [table] using held))

end Crypto.Ed25519.PublicKey.RISCV64
