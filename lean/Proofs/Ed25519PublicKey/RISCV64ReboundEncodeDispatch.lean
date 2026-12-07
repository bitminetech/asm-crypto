import Proofs.Ed25519PublicKey.RISCV64ReboundPointResult
import Proofs.Ed25519PublicKey.SailEd25519PublicKeyEncodeDecode

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Baseline (BorrowScope)

def reboundEncodeEntry (s : CPU) := execute publicKeyEncodeCall s

theorem reboundEncode_arguments (s : CPU) :
    let call := reboundEncodeEntry s
    call.reg 10#5 = s.reg 8#5 ∧ call.reg 11#5 = s.reg 2#5 + 64#64 ∧
      call.reg 2#5 = s.reg 2#5 ∧ call.mem = s.mem ∧
      call.reg 1#5 = s.pc + 8#64 ∧ call.pc = s.pc + 3898#64 := by
  simp (config := {decide := true}) [reboundEncodeEntry, execute, publicKeyEncodeCall,
    Crypto.Poly1305.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

private theorem reboundEncode_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < publicKeyEncodeImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk publicKeyEncodeImage m n := by
  apply ed25519publickeyencodeDecodeAtStarts m profile
  rw [← Option.some.inj ed25519publickeyencodeDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem reboundEncodePlacement {base : Addr} {s : CPU}
    (source : CallerText publicKeyInstructions base 96 s)
    (site : s.pc = base + 54#64) (even : s.pc.toNat % 2 = 0) :
    SegmentAccess publicKeyEncodeImage publicKeyEncodeCall s (reboundEncodeEntry s) := by
  have split : publicKeyInstructions.take 23 ++ publicKeyEncodeImage ++ publicKeyInstructions.drop 26 =
      publicKeyInstructions := by decide +kernel
  exact segmentFromLoadedText base (publicKeyInstructions.take 23) publicKeyEncodeImage (publicKeyInstructions.drop 26)
    publicKeyEncodeCall site even (by rw [split]; exact source.loaded) 96 source.ram source.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

private def encoderOutRegs := (publicPath publicKeyEncodeCall [0, 2, 8]).getD []

theorem reboundEncode_matched {base : Addr} {s t : CPU} {borrow : BorrowScope}
    (l : CallerText publicKeyInstructions base 96 s) (r : CallerText publicKeyInstructions base 96 t)
    (ls : ScopedPermissions borrow s.mem) (rs : ScopedPermissions borrow t.mem)
    (pc : s.pc = base + 54#64) (even : s.pc.toNat % 2 = 0)
    (same : PublicFlow [0, 2, 8] s t) :
    ∃ events, BorrowedSailTrace borrow.protected s events (reboundEncodeEntry s) ∧
      BorrowedSailTrace borrow.protected t events (reboundEncodeEntry t) ∧
      PublicFlow [0, 1, 2, 10, 11] (reboundEncodeEntry s) (reboundEncodeEntry t) ∧
      events.length ≤ 128 := by
  have flow : publicPath publicKeyEncodeCall [0, 2, 8] = some encoderOutRegs := by decide +kernel
  obtain ⟨events, a, b, visible, bound⟩ := borrowedSegment_matchedPublic_count
    (reboundEncodePlacement l pc even)
    (reboundEncodePlacement r (same.pc.symm.trans pc) (by rw [← same.pc]; exact even))
    ls rs (by decide +kernel) (by decide +kernel) reboundEncode_decode flow same
  have subset : ∀ r : Reg, r ∈ [0, 2, 10, 11] → r ∈ encoderOutRegs := by decide +kernel
  refine ⟨events, a, b, ⟨visible.pc, ?_⟩, by rw [bound]; decide +kernel⟩
  intro reg held
  by_cases link : reg = 1#5
  · subst reg
    exact (reboundEncode_arguments s).2.2.2.2.1.trans
      ((congrArg (· + 8#64) same.pc).trans (reboundEncode_arguments t).2.2.2.2.1.symm)
  · exact visible.regs reg (subset reg (by simpa [link] using held))

end Crypto.Ed25519.PublicKey.RISCV64
