import Proofs.BlsPsi2.RISCVSelectStage

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

theorem x_select_ready {base : Addr} {c : Invocation base} {s t out : CPU} {events}
    (e : ScaleEntry c s t) (result : ScaleResult c t out events) : BeforeSelect c false out := by
  have bits := affine_entry c
  have mask : out.reg 18 = t.reg 18 := result.stable 3
  have point : out.reg 9 = t.reg 9 := result.stable 2
  refine ⟨result.returned,point.trans e.point,?_,result.stack.trans e.stack,scale_context e result⟩
  rw [mask,e.mask,bits.mask,finite_scan c]

def negateCPU (s : CPU) := Child.negate.entered s
def negateTrace (s : CPU) := observations (Child.negate.args ++ [Child.negate.call]) s

structure NegEntry {base : Addr} (c : Invocation base) (s t : CPU) : Prop where
  pc : t.pc = Child.negate.base base
  link : t.reg 1 = base+128#64
  dst : t.reg 10 = (temporary (pointArea c.cpu).base).base
  src : t.reg 11 = (affineArea (scratch c.cpu).base 1).base
  stack : t.reg 2 = c.cpu.reg 2-304#64
  point : t.reg 9 = c.cpu.reg 10
  mask : t.reg 18 = finiteMask (finite c.cpu)
  mem : t.mem = s.mem
  ctx : Context c t

private theorem branch_keeps_mask (s : CPU) : (loopBack.step s).reg 18 = s.reg 18 := by
  rw [branch_step]
  split
  · exact Crypto.RISCV64.reg_advance _ _ _
  · rfl

private theorem selection_step_masks (s : CPU) : (iteration s).reg 18 = s.reg 18 := by
  let mid := runDecoded selectPrefix s
  have body : mid.reg 18 = s.reg 18 :=
    Crypto.AES128CTR.RISCV64.run_keeps_register selectPrefix s 18 (by decide +kernel)
  exact (branch_keeps_mask mid).trans body

attribute [local irreducible] selectionMany in
private theorem selection_keeps_mask (s : CPU) (n : Nat) :
    (selectionMany s n).reg 18 = s.reg 18 := by
  induction n with
  | zero => rw [selectionMany]
  | succ n prior =>
    rw [selectionMany]
    exact (selection_step_masks (selectionMany s n)).trans prior

set_option maxRecDepth 14000 in
theorem neg_setup {base : Addr} {c : Invocation base} {s : CPU} (ready : BeforeSelect c false s) :
    Replay riscvInstructions base (selectedCPU false s) (negateTrace (selectedCPU false s))
      (negateCPU (selectedCPU false s)) ∧
    NegEntry c (selectedCPU false s) (negateCPU (selectedCPU false s)) := by
  let completed := selectedCPU false s
  have first := select_entry ready
  obtain ⟨_,result,ctx⟩ := select_stage ready
  have pc : completed.pc = base+118#64 := by
    exact result.pc.trans (by
      change (if (12 : Nat) = 12 then (selectCPU false s).pc+20#64 else _) = _
      rw [if_pos rfl,first.pc,BitVec.add_assoc]
      rfl)
  have facts := neg_arguments completed
  have callPC : (Child.negate.ready completed).pc = base+BitVec.ofNat 64 Child.negate.site := by
    exact facts.1.pc.trans (by rw [pc,BitVec.add_assoc]; rfl)
  have path := child_setup_replay .negate pc (ctx.mapped.loaded .wrapper) (ctx.mapped.grants .wrapper)
  have called := child_entry .negate callPC
  have point : completed.reg 9 = c.cpu.reg 10 := result.point.trans first.point
  have sp : completed.reg 2 = c.cpu.reg 2-304#64 := result.stack.trans first.stack
  have stable : completed.reg 18 = s.reg 18 :=
    (selection_keeps_mask (selectCPU false s) 12).trans (select_arguments s false).1.mask
  refine ⟨path,⟨called.pc,called.ret,?_,?_,?_,?_,?_,called.mem.trans facts.1.mem,ctx.advance path⟩⟩
  · exact (called.reg _ (by decide)).trans (facts.2.1.trans (by rw [point]; rfl))
  · rw [scratch_shape]
    exact (called.reg _ (by decide)).trans (facts.2.2.trans (congrArg (· + 96#64) sp))
  · exact (called.reg _ (by decide)).trans (facts.1.stack.trans sp)
  · exact (called.reg _ (by decide)).trans (facts.1.point.trans point)
  · exact (called.reg _ (by decide)).trans (facts.1.mask.trans (stable.trans ready.mask))

end Crypto.BlsPsi2.RISCV64
