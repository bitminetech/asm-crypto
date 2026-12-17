import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVCapacity
import Proofs.KzgComputeChallenge.RISCVEntry

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run run_append framed frame frame_effect)

def capture := (enterOps.drop 14).take 10

theorem entry_split : enter ++ capacity =
    frame 0 ++ (capture ++ (enter.drop 24 ++ capacity)) := by
  rw [enter_bytes]
  rfl

theorem entry_run (s : CPU) :
    run (enter ++ capacity) s = guardRun (run capture (framed 0 s)) := by
  rw [entry_split, run_append, frame_effect 0 s, run_append]
  rfl

structure Captured (s u : CPU) : Prop where
  pc : u.pc = s.pc + 26#64
  stack : u.reg 2#5 = s.reg 2#5
  memory : u.mem = s.mem
  gp : u.reg 3#5 = s.reg 3#5
  tp : u.reg 4#5 = s.reg 4#5
  commitments : u.reg 9#5 = s.reg 10#5
  commitmentIndices : u.reg 18#5 = s.reg 11#5
  cellIndices : u.reg 19#5 = s.reg 12#5
  cells : u.reg 20#5 = s.reg 13#5
  proofs : u.reg 21#5 = s.reg 14#5
  dest : u.reg 22#5 = s.reg 15#5
  result : u.reg 23#5 = s.reg 16#5
  m : u.reg 24#5 = s.mem.read64 (s.reg 10#5 + 16#64)
  n : u.reg 25#5 = s.mem.read64 (s.reg 11#5 + 16#64)
  counts : u.reg 7#5 = u.reg 24#5 + u.reg 25#5

theorem capture_effect (s : CPU) : Captured s (run capture s) := by
  constructor <;> simp (config := {decide := true}) [capture,enterOps,run,Op.step,scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    reg_advance,reg_put,pc_advance,Crypto.RISCV64.pc_put,BitVec.add_assoc,
    show s.reg 0#5 = 0#64 from reg_zero s, Crypto.RISCV64.Width.load]

#print axioms entry_run
#print axioms capture_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
