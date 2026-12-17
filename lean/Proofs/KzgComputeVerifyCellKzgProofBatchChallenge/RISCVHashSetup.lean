import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVCapacity

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

def hashWork (s : CPU) := s.reg 22 + 2288#64 + (s.reg 24 <<< 3)

def hashSize (s : CPU) :=
  CellChallenge.scratchWord (s.mem.read64 (s.reg 22)) (s.mem.read64 (s.reg 22 + 16#64))

def hashReady (s : CPU) : CPU :=
  let a := ((s.put 10 (s.reg 22)).put 5 4096).put 5 2288
  let b := ((a.put 11 (s.reg 22 + 2288#64)).put 5 (s.reg 24 <<< 3)).put 11 (hashWork s)
  let m := s.mem.read64 (s.reg 22)
  let n := s.mem.read64 (s.reg 22 + 16#64)
  let c := (((b.put 12 (s.reg 22 + 64#64)).put 5 m).put 6 n).put 7 48
  let d := (((c.put 5 (m * 48#64)).put 7 4096).put 7 2112).put 6 (n * 2112#64)
  let e := (d.put 5 (m * 48#64 + n * 2112#64)).put 5 (hashSize s)
  (e.advance 58).write (s.mem.write64 (hashWork s) (hashSize s))

theorem hashArgs_effect (s : CPU) : run hashArgs s = hashReady s := by
  rw [hashArgs_bytes]
  simp (config := {decide := true}) [hashArgsOps,hashReady,hashWork,hashSize,CellChallenge.scratchWord,
    run,scalar,Op.step,Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Crypto.RISCV64.Width.load,
    reg_advance,reg_put,show s.reg 0#5 = 0 from reg_zero s,BitVec.ofNat_mul]
  all_goals simp (config := {decide := true}) [CPU.advance,CPU.put,CPU.write,
    Crypto.RISCV64.Width.store,BitVec.add_assoc]

#print axioms hashArgs_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
