import Proofs.Ed25519PointDecode.RISCV64Segments

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Width)
open Crypto.Poly1305.RISCV64 (Op scalar execute decodeChunk dataEvents)
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace observePolyCode)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

def initConstants : List Op :=
  [scalar (.store .double 0 2 288) 2, scalar (.store .double 0 2 296) 2,
   scalar (.store .double 0 2 304) 2, scalar (.store .double 0 2 312) 2,
   scalar (.addi 5 0 1) 2, scalar (.store .double 5 2 320) 2,
   scalar (.store .double 0 2 328) 2, scalar (.store .double 0 2 336) 2,
   scalar (.store .double 0 2 344) 2]

theorem initConstants_decoded : (image 33 9).mapM decodeChunk = some initConstants := by
  decide +kernel

theorem initConstants_effect (s : CPU) :
    let t := execute initConstants s
    let sp := s.reg 2#5
    t.pc = s.pc + 18#64 ∧ t.reg 2#5 = sp ∧ t.reg 8#5 = s.reg 8#5 ∧ t.reg 9#5 = s.reg 9#5 ∧
    t.mem = (s.mem
      |>.write64 (sp + 288#64) 0 |>.write64 (sp + 296#64) 0
      |>.write64 (sp + 304#64) 0 |>.write64 (sp + 312#64) 0
      |>.write64 (sp + 320#64) 1 |>.write64 (sp + 328#64) 0
      |>.write64 (sp + 336#64) 0 |>.write64 (sp + 344#64) 0) := by
  simp (config := {decide := true}) [initConstants, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Width.store, CPU.advance, CPU.write, CPU.put, CPU.reg,
    BitVec.add_assoc]

set_option maxRecDepth 16000 in
theorem initConstantsSail {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + 88#64)
    (even : s.pc.toNat % 2 = 0)
    (permissions : ScopedPermissions scope s.mem)
    (data : ∀ a ∈ dataEvents initConstants s,
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    BorrowedSailTrace scope.protected s (observePolyCode initConstants s)
      (execute initConstants s) := by
  apply segment (start := 33) (count := 9) _ text pc even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · exact data

end Crypto.Ed25519.PointDecode.RISCV64
