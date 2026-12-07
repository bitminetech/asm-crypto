import Proofs.BlsPsi2.RISCVThroughMask

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg)

structure AffineEntry {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = Child.affine.base base
  input : s.reg 10 = (pointArea c.cpu).base
  output : s.reg 11 = (scratch c.cpu).base
  stack : s.reg 2 = c.cpu.reg 2-304#64
  link : s.reg 1 = base+70#64
  point : s.reg 9 = c.cpu.reg 10
  mask : s.reg 18 = finiteMask (reduce (scanCPU c.cpu) 12 != 0)
  ctx : Context c s
  scanMemory : s.mem = (scannedCPU c.cpu).mem
  unchanged : ∀ p, ¬(frame c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p

attribute [local irreducible] maskedCPU affineCPU in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem affine_entry {base : Addr} (c : Invocation base) : AffineEntry c (affineCPU c.cpu) := by
  let masked := maskedCPU c.cpu
  let args := Child.affine.ready masked
  let s := affineCPU c.cpu
  have head := masked_entry c.cpu
  have prepare := affine_arguments masked
  have atCall : args.pc = base+BitVec.ofNat 64 Child.affine.site := by
    change (Crypto.AES128CTR.RISCV64.runDecoded affineArgs masked).pc = _
    rw [prepare.1.pc,show masked.pc = _ from head.pc,c.pc,BitVec.add_assoc]
    rfl
  have shot := child_entry .affine atCall
  have entry : s = Child.affine.call.step args := by simp only [s,affineCPU,Child.entered,args,masked]
  have resultPC : s.pc = Child.affine.base base := (congrArg CPU.pc entry).trans shot.pc
  have keeps (r : Reg) (other : r ≠ 1) : s.reg r = args.reg r :=
    (congrArg (fun x : CPU => x.reg r) entry).trans (shot.reg r other)
  have mem : s.mem = (scannedCPU c.cpu).mem := by
    exact (congrArg CPU.mem entry).trans (shot.mem.trans (prepare.1.mem.trans head.memory))
  refine ⟨resultPC,?_,?_,?_,?_,?_,?_,?_,mem,?_⟩
  · exact (keeps _ (by decide)).trans (prepare.2.1.trans head.point)
  · rw [scratch_shape]
    exact (keeps _ (by decide)).trans (prepare.2.2.trans head.sp)
  · exact (keeps _ (by decide)).trans (prepare.1.stack.trans head.sp)
  · exact (congrArg (fun x : CPU => x.reg 1) entry).trans shot.ret
  · exact (keeps _ (by decide)).trans (prepare.1.point.trans head.point)
  · exact (keeps _ (by decide)).trans (prepare.1.mask.trans head.bits)
  · exact (Context.initial c).advance (through_affine_setup c)
  · intro p outside
    exact (congrArg (fun m : Arm64.Memory => m.cells p) mem).trans (scanned_outside c p outside)

end Crypto.BlsPsi2.RISCV64
