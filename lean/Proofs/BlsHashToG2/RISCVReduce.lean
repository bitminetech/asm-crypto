import Proofs.BlsHashToG2.RISCVScan
import Proofs.BlsHashToG2.Zero
import Proofs.BlsFpMul.RISCVExit

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (Words)

private theorem reduce_z (m : Crypto.RISCV64.Memory) (p : Addr) :
    Crypto.BlsFp2SignBit.RISCV64.StandardCall.reduceWords m p 0#64 12 =
      (readLimbs m p).orReduce ||| (readLimbs m (p + 48#64)).orReduce := by
  simp only [Crypto.BlsFp2SignBit.RISCV64.StandardCall.reduceWords, readLimbs, Words.orReduce, BitVec.zero_or,
    BitVec.add_assoc, BitVec.or_assoc]
  rfl


def afterScan (s : CPU) := scanned (scanReady s)

structure Scanned (s t : CPU) : Prop where
  reduced : t.reg 5#5 = zWord s.mem (s.reg 21#5 + 1416#64)
  gp : t.reg 3#5 = s.reg 3#5
  tp : t.reg 4#5 = s.reg 4#5
  output : t.reg 20#5 = s.reg 20#5
  input : t.reg 21#5 = s.reg 21#5
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 24#64

theorem scan_effect (s : CPU) : Scanned s (afterScan s) := by
  have setup := scan_prepared s
  have run := scan_finished s
  obtain ⟨gp,tp,out,inp⟩ := scan_fixed (scanReady s) 12
  refine ⟨?_,gp.trans setup.gp,tp.trans setup.tp,out.trans setup.output,
    inp.trans setup.input,run.stack.trans setup.sp,run.memory.trans setup.memory,?_⟩
  · unfold afterScan
    rw [run.aggregate,setup.memory,setup.acc,setup.cursor,reduce_z,zWord]
    simp only [BitVec.add_assoc]
    rfl
  · unfold afterScan
    rw [run.pc,if_neg (by decide : 12 ≠ 0),setup.pc,BitVec.add_assoc]
    rfl

#print axioms scan_effect

end Crypto.BlsHashToG2.RISCV64
