import Proofs.KzgChallenge.RISCVInvocation

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.HMACSHA256.ARM64 (writeWords)

def domainStart (base : Addr) : Addr := (domainRegion base).base
def domainLowWord : Addr := 0x4556424f4c425346#64
def domainHighWord : Addr := 0x5f31565f59464952#64
def blobLengthWord : Addr := 0x0010000000000000#64

def writtenDomain (s : CPU) (pool : Addr) : CPU :=
  let p := s.reg 20#5
  let mem := ((s.mem.write64 (p + 24#64) domainLowWord).write64
    (p + 32#64) domainHighWord).write64 (p + 40#64) 0#64
  (((s.advance 36).put 6#5 pool).put 5#5 blobLengthWord).write (mem.write64 (p + 48#64) blobLengthWord)

theorem domain_address (base : Addr) :
    base + 66#64 + 0x3000#64 + 0x4ee#64 = domainStart base := by
  simp [domainStart, domainRegion, BitVec.add_assoc]

set_option maxHeartbeats 2000000 in
theorem domain_effect (base : Addr) (s : CPU) (pc : s.pc = base + 66#64)
    (lo : s.mem.read64 (domainStart base) = domainLowWord)
    (hi : (s.mem.write64 (s.reg 20#5 + 24#64) domainLowWord).read64 (domainStart base + 8#64) =
      domainHighWord) :
    execute domainCode s = writtenDomain s (domainStart base) := by
  have pool : s.pc + 0x3000#64 + 0x4ee#64 = domainStart base := by rw [pc, domain_address]
  simp (config := {decide := true}) [execute, domainCode, scalar, liftInstruction, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.Width.store, Crypto.RISCV64.Width.load, writtenDomain, pool, lo, hi]
  all_goals simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write,
    BitVec.add_assoc, Vector.set_set, blobLengthWord]

end Crypto.Kzg.Challenge.RISCV64
