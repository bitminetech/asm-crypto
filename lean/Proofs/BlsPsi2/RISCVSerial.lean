import Proofs.BlsPsi2.RISCVPoint
import Proofs.BlsPsi2.RISCVRetire
import Proofs.BlsPsi2.RISCVPairedTrace

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access memoryEvent)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

structure Serial {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  point : readState out.mem (pointArea c.cpu).base = reference (originalPoint c.cpu)
  status : out.reg 10 = 0#64
  pc : out.pc = c.cpu.reg 1
  sp : out.reg 2 = c.cpu.reg 2
  regs : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : out.reg 3 = c.cpu.reg 3 ∧ out.reg 4 = c.cpu.reg 4
  memory : ∀ p, ¬(frame c.cpu).Contains p → ¬(pointArea c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem final_keeps {base : Addr} {c : Invocation base} {a u : CPU}
    (l : AffineResult (affineCall c) a) (o : Outer c a u) (p : Addr)
    (outsideFrame : ¬(frame c.cpu).Contains p) (outsidePoint : ¬(pointArea c.cpu).Contains p) :
    (normalizedCPU (normalizedInput u)).mem.cells p = c.cpu.mem.cells p := by
  have temp : ¬(temporary (pointArea c.cpu).base).Contains p :=
    fun h => outsidePoint (coordinate_inside c.point.extent 2 p h)
  have other (y : Bool) : ¬(selectedDst c.cpu y).Contains p :=
    fun h => outsidePoint (coordinate_inside c.point.extent _ p h)
  have x := select_keeps o.chooseX p (other false)
  have ng := o.neg.outside p temp (fun h => outsideFrame (neg_frame_inside c p h))
  have y : (normalizedInput u).mem.cells p = (negOutput u).mem.cells p :=
    by rw [normalizedInput]; exact select_keeps o.chooseY p (other true)
  have n := normalized_keeps o.normalTail p temp
  exact n.trans (y.trans (ng.trans ((congrArg (fun m : Arm64.Memory => m.cells p) o.negEntry.mem).trans
    (x.trans (scaled_keeps l o p outsideFrame temp)))))

attribute [local irreducible] affineCPU scaleCPU selectedCPU normalizedCPU negInput negOutput normalizedInput in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3500000 in
theorem outer_serial {base : Addr} {c : Invocation base} {a u : CPU} {events}
    (path : AffineNative (affineCall c) (affineCPU c.cpu) events a)
    (l : AffineResult (affineCall c) a) (o : Outer c a u) :
    Serial c (finalCPU u) := by
  let before := normalizedCPU (normalizedInput u)
  have out : Restored c.cpu before (finalCPU u) :=
    return_effect c.cpu before o.normalTail.stack (outer_words l o) c.returnAligned
  refine ⟨?_,out.status.trans o.normalTail.status,out.pc,out.sp,out.keep,?_,?_⟩
  · exact (congrArg (fun m : Arm64.Memory => readState m (pointArea c.cpu).base) out.memory).trans (outer_point l o)
  · have keep (r : Reg) (which : r = 3 ∨ r = 4) : before.reg r = c.cpu.reg r := by
      have allowed : r ∈ Crypto.BlsG2Affine.RISCV64.AbiRegs := by
        rcases which with rfl | rfl <;> decide
      have p := wrapper_platform (through_affine_setup c) (Context.initial c) r which
      have keepAffine := l.regs r allowed
      change a.reg r = (affineCPU c.cpu).reg r at keepAffine
      have sc := wrapper_platform o.scalePrep (affine_context path l) r which
      have scaleReg : u.reg r = (scaleCPU a).reg r := by
        rcases which with rfl | rfl
        · exact o.scale.platform.1
        · exact o.scale.platform.2
      have selectX := wrapper_platform o.selectX o.chooseX.ctx r which
      have negPrep := wrapper_platform o.negPrep (o.chooseX.ctx.advance o.selectX) r which
      have neg := neg_platform o.negEntry o.neg.run r which
      have selectY := wrapper_platform o.selectY o.chooseY.ctx r which
      have norm := wrapper_platform o.normal o.beforeNormal.ctx r which
      exact norm.trans (selectY.trans (neg.trans (negPrep.trans (selectX.trans (scaleReg.trans (sc.trans (keepAffine.trans p)))))))
    exact ⟨out.platform.1.trans (keep 3 (.inl rfl)),out.platform.2.trans (keep 4 (.inr rfl))⟩
  · intro p outsideFrame outsidePoint
    exact (congrArg (fun m : Arm64.Memory => m.cells p) out.memory).trans
      (final_keeps l o p outsideFrame outsidePoint)

end Crypto.BlsPsi2.RISCV64
