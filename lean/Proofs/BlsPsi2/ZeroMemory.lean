import Proofs.BlsPsi2.ARMZero
import Proofs.BlsPsi2.RISCVScanMany
import Proofs.BlsPsi2.X86ScanMany
import Proofs.X86_64.Memory64

namespace Crypto.BlsPsi2

open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsPsi2.ARM64 (zeroInput)
open Crypto.X86_64 (byteView byteView_read64)

def scanWords (m : Arm64.Memory) (start : BitVec 64) (accumulator : BitVec 64) : Nat → BitVec 64
  | 0 => accumulator
  | n+1 => scanWords m start accumulator n ||| m.read64 (start+BitVec.ofNat 64 (8*n))

set_option maxRecDepth 14000 in
theorem scan_words_zero (m : Arm64.Memory) (start : BitVec 64) :
    scanWords m start 0#64 12 = zeroInput m start := by
  simp only [scanWords,zeroInput,readWords,Words.orReduce,BitVec.zero_or,BitVec.or_assoc,BitVec.add_assoc,
    show BitVec.ofNat 64 (8*0) = 0#64 from rfl,BitVec.add_zero]
  rfl

theorem riscv_reduce_words (s : Crypto.RISCV64.CPU) (n : Nat) :
    RISCV64.reduce s n = scanWords s.mem (s.reg 29) (s.reg 5) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [RISCV64.reduce,scanWords,ih]

theorem x86_reduce_words (s : X86.Cpu) (n : Nat) :
    X86_64.reduce s n = scanWords (byteView s.mem) (s.regs.get .rcx) (s.regs.get .rax) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [X86_64.reduce,scanWords,ih,byteView_read64]

end Crypto.BlsPsi2
