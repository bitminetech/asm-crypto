import Proofs.BlsPsi.RISCVArguments
import Proofs.BlsPsi.RISCVHeadFrame

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.BlsPsi2 (finiteMask xyArea)
open Crypto.BlsPsi2.RISCV64 (reduce)
open Crypto.RISCV64 (Addr CPU Reg)

def affineScratch (s : CPU) : Region := Crypto.HMACSHA256.regionSlice (frame s) 1648 192

theorem affine_scratch_shape (s : CPU) : affineScratch s = xyArea (s.reg 2-400#64) := by
  unfold affineScratch frame
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  rfl

structure AffineEntry {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = Child.affine.base base
  input : s.reg 10 = (pointArea c.cpu).base
  output : s.reg 11 = (affineScratch c.cpu).base
  stack : s.reg 2 = c.cpu.reg 2-400#64
  link : s.reg 1 = base+72#64
  point : s.reg 18 = c.cpu.reg 10
  result : s.reg 9 = c.cpu.reg 11
  mask : s.reg 20 = finiteMask (reduce (scanCPU c.cpu) 12 != 0)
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
    change (Child.affine.ready masked).pc = _
    rw [prepare.pc,show masked.pc = _ from head.pc,c.pc,BitVec.add_assoc]
    rfl
  have shot := child_entry .affine atCall
  have entry : s = Child.affine.call.step args := by simp only [s,affineCPU,Child.entered,args,masked]
  have resultPC : s.pc = Child.affine.base base := (congrArg CPU.pc entry).trans shot.pc
  have keeps (r : Reg) (other : r ≠ 1) : s.reg r = args.reg r :=
    (congrArg (fun x : CPU => x.reg r) entry).trans (shot.reg r other)
  have mem : s.mem = (scannedCPU c.cpu).mem := by
    exact (congrArg CPU.mem entry).trans (shot.mem.trans (prepare.mem.trans head.memory))
  refine ⟨resultPC,?_,?_,?_,?_,?_,?_,?_,?_,mem,?_⟩
  · exact (keeps _ (by decide)).trans (prepare.input.trans head.point)
  · rw [affine_scratch_shape]
    exact (keeps _ (by decide)).trans (prepare.output.trans head.sp)
  · exact (keeps _ (by decide)).trans (prepare.stack.trans head.sp)
  · exact (congrArg (fun x : CPU => x.reg 1) entry).trans shot.ret
  · exact (keeps _ (by decide)).trans (prepare.points.2.trans head.point)
  · exact (keeps _ (by decide)).trans (prepare.points.1.trans head.result)
  · exact (keeps _ (by decide)).trans (prepare.mask.trans head.bits)
  · exact (Context.initial c).advance (through_affine_setup c)
  · intro p outside
    exact (congrArg (fun m : Arm64.Memory => m.cells p) mem).trans (scanned_outside c p outside)

end Crypto.BlsPsi.RISCV64
