import Proofs.BlsPsi2.RISCVAfterAffine

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)

def scaleCPU (s : CPU) := Child.scale.entered s
def scaleTrace (s : CPU) : List (List Access) := observations (Child.scale.args ++ [Child.scale.call]) s

structure ScaleEntry {base : Addr} (c : Invocation base) (s t : CPU) : Prop where
  pc : t.pc = Child.scale.base base
  exit : t.reg 1 = base+88#64
  stack : t.reg 2 = c.cpu.reg 2-304#64
  point : t.reg 9 = c.cpu.reg 10
  mask : t.reg 18 = (affineCPU c.cpu).reg 18
  dst : t.reg 10 = (temporary (pointArea c.cpu).base).base
  src : t.reg 11 = (scratch c.cpu).base
  scalar : t.reg 12 = (scalarArea base).base
  mem : t.mem = s.mem
  ctx : Context c t

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem scale_setup {base : Addr} {c : Invocation base} {s : CPU} {events}
    (path : Crypto.BlsG2Affine.RISCV64.Native (affineCall c) (affineCPU c.cpu) events s)
    (result : Crypto.BlsG2Affine.RISCV64.SerialResult (affineCall c) s) :
    Replay riscvInstructions base s (scaleTrace s) (scaleCPU s) ∧ ScaleEntry c s (scaleCPU s) := by
  have head := affine_entry c
  have prior := affine_context path result
  have start : s.pc = base+70#64 := result.returns.trans head.link
  have savedSP : s.reg 2 = c.cpu.reg 2-304#64 := result.stack.trans head.stack
  have point : s.reg 9 = c.cpu.reg 10 := (result.regs _ (by decide)).trans head.point
  have prep := scale_arguments s
  have moved : (Child.scale.ready s).pc = base+BitVec.ofNat 64 Child.scale.site := by
    exact prep.1.pc.trans (by rw [start,BitVec.add_assoc]; rfl)
  have linked := child_setup_replay .scale start (prior.mapped.loaded .wrapper) (prior.mapped.grants .wrapper)
  have entered := child_entry .scale moved
  have dst : s.reg 9+192#64 = (temporary (pointArea c.cpu).base).base := by
    rw [point]
    rfl
  have src : s.reg 2 = (scratch c.cpu).base := by rw [scratch_shape]; exact savedSP
  refine ⟨linked,⟨entered.pc,entered.ret,?_,?_,?_,?_,?_,?_,entered.mem.trans prep.1.mem,prior.advance linked⟩⟩
  · exact (entered.reg _ (by decide)).trans (prep.1.stack.trans savedSP)
  · exact (entered.reg _ (by decide)).trans (prep.1.point.trans point)
  · exact (entered.reg _ (by decide)).trans (prep.1.mask.trans (result.regs _ (by decide)))
  · exact (entered.reg _ (by decide)).trans (prep.2.1.trans dst)
  · exact (entered.reg _ (by decide)).trans (prep.2.2.1.trans src)
  · exact (entered.reg _ (by decide)).trans (prep.2.2.2.trans (by
      rw [start, BitVec.add_assoc]
      rfl))

end Crypto.BlsPsi2.RISCV64
