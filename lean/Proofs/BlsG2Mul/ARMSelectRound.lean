import Proofs.BlsG2Mul.ARMLatch

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

namespace Crypto.BlsG2Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded)

def selectRound (s : State) : State := runDecoded latchCode (runDecoded selectWord s)

structure RoundView (s out : State) (bit : Bool) (i : Fin 36) : Prop where
  cursor : out.readReg64 .x13 = offset (i.val + 1)
  bitreg : out.readReg64 .x10 = s.readReg64 .x10
  point : out.readReg64 .x20 = s.readReg64 .x20
  output : out.readReg64 .x19 = s.readReg64 .x19
  index : out.readReg64 .x21 = s.readReg64 .x21
  scalar : out.readReg64 .x22 = s.readReg64 .x22
  scratch : out.readReg64 .x14 = s.readReg64 .x14
  stack : out.sp = s.sp
  mem : out.mem = s.mem.write64 (dst s) (s.mem.read64 (if bit then src s else dst s))
  status : out.status = s.status
  pc : out.pc = s.pc + (if i.val + 1 ≠ 36 then 0#64 else 32#64)

theorem selectRound_effect (s : State) (bit : Bool) (i : Fin 36)
    (hbit : s.readReg64 .x10 = if bit then 1#64 else 0#64)
    (hc : s.readReg64 .x13 = offset i.val)
    (hr1 : s.mem.canRead (dst s) 8 = true)
    (hr2 : s.mem.canRead (src s) 8 = true)
    (hw : s.mem.canWrite (dst s) 8 = true) :
    RoundView s (selectRound s) bit i := by
  have sf := selectWord_frame s bit hbit hr1 hr2 hw
  have sm := selectWord_effect s bit hbit hr1 hr2 hw
  have lf := latch_effect (runDecoded selectWord s) i (sf.cursor.trans hc)
  unfold selectRound
  constructor
  · exact lf.cursor
  · exact lf.bit.trans sf.bit
  · exact lf.point.trans sf.point
  · exact lf.output.trans sf.output
  · exact lf.index.trans sf.index
  · exact lf.scalar.trans sf.scalar
  · exact lf.scratch.trans sf.scratch
  · exact lf.stack.trans sf.stack
  · exact lf.mem.trans sm
  · exact lf.status.trans sf.status
  · rw [lf.pc, sf.pc]
    split <;> simp [BitVec.add_assoc]

#print axioms selectRound_effect
end Crypto.BlsG2Mul.ARM64
