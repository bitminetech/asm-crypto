import Proofs.BlsG2Add.RISCVChild
import Proofs.AES128CTR.RISCV64OperandGrants

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp6Mul (reduced)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp2Mul (read_field_agree fieldRegion)
open Crypto.AES128CTR.RISCV64 (runDecoded run_core observations DataGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure StageWalk {base : Addr} (c : Invocation base) (stage : Stage)
    (site : Nat) (s : CPU) (events : List (List Access)) : Prop where
  places : Placed c.cpu (entered stage site s)
  context : Context c.cpu (entered stage site s)
  located : Located c.cpu (entered stage site s) stage
  left : reduced (operandValue (layout c.cpu) (entered stage site s).mem stage.left)
  right : reduced (operandValue (layout c.cpu) (entered stage site s).mem stage.right)
  link : (entered stage site s).reg 1 = c.cpu.pc + BitVec.ofNat 64 (site+4)
  fresh : stage.fresh
  trace : events = observations (transfer stage site) s ++ leafEvents (entered stage site s) stage

theorem stage_run {base : Addr} (c : Invocation base) (stage : Stage) {s : CPU} {off offset : Nat}
    (atStart : AtWrapper c.cpu s off) (atSite : off + argumentBytes stage = offset)
    (code : checkFragment riscvInstructions off (transfer stage offset) = true)
    (returnAligned : (c.cpu.pc+BitVec.ofNat 64 (offset+4)).toNat % 2 = 0)
    (fresh : stage.fresh)
    (left : reduced (operandValue (layout c.cpu) s.mem stage.left))
    (right : reduced (operandValue (layout c.cpu) s.mem stage.right)) :
    ∃ out events, Path c.cpu s events out ∧ StageWalk c stage offset s events ∧
      AtWrapper c.cpu out (offset+4) ∧ StageEffect (layout c.cpu) stage s.mem out.mem ∧
      (out.reg 20 = s.reg 20 ∧ out.reg 21 = s.reg 21) := by
  let entry := entered stage offset s
  have p := argument_effect stage s
  have px : (prepared stage s).pc = c.cpu.pc + BitVec.ofNat 64 offset := by
    rw [p.pc,atStart.pc,BitVec.add_assoc,← BitVec.ofNat_add,atSite]
  obtain ⟨enteredPC, enteredLink, entryMem⟩ := call_effect c.cpu.pc stage offset s px
  have prelude : runDecoded (transfer stage offset) s = entry := by
    unfold transfer
    rw [run_core, Crypto.Poly1305.RISCV64.execute_append]
    rfl
  have headPath := Path.one atStart.placed Image.wrapper code atStart.pc (DataGrants.no_memory _ _ (transfer_empty stage offset))
  rw [prelude] at headPath
  have enteredReg (reg : Crypto.RISCV64.Reg) (stable : reg ≠ 1#5) : entry.reg reg = (prepared stage s).reg reg := by
    change ((prepared stage s).put 1 ((prepared stage s).pc+4#64)).reg reg = _
    have neq : reg ≠ (1 : Crypto.RISCV64.Reg) := stable
    simp only [Crypto.RISCV64.reg_put, if_neg neq]
    split
    · rename_i zero
      rw [zero,Crypto.RISCV64.reg_zero]
    · rfl
  have opAddr (operand : Operand) :
      operandAddress s operand = (operandRegion (layout c.cpu) operand).base := by
    cases operand with
    | first i => rw [operandAddress,atStart.first]; rfl
    | second i => rw [operandAddress,atStart.second]; rfl
    | temporary i => rw [operandAddress,atStart.stack]; rfl
  have loc : Located c.cpu entry stage := ⟨enteredPC.trans (child_location c.cpu stage.callee).symm,
    by
      have arg := p.output
      split <;> rename_i h <;> simp only [h, if_true, if_false] at arg <;>
        exact (enteredReg _ (by decide)).trans (arg.trans (opAddr _)),
    (enteredReg 10 (by decide)).trans (p.left.trans (opAddr _)),
    fun binary => (enteredReg 11 (by decide)).trans ((p.right binary).trans (opAddr _)),
    (enteredReg 2 (by decide)).trans (p.workspace.trans atStart.stack),
    enteredLink.symm ▸ returnAligned⟩
  have pool : Pool c.cpu entry := by
    exact ⟨by rw [entryMem]; exact atStart.pool.words, by rw [entryMem]; exact atStart.pool.arithmetic, by rw [entryMem]; exact atStart.pool.inverse⟩
  have grants : Context c.cpu entry := ⟨pool, fun a h => headPath.keeps_grant a (atStart.grants _ h)⟩
  have image := headPath.keeps_placed atStart.placed
  have l : reduced (operandValue (layout c.cpu) entry.mem stage.left) := by rwa [entryMem]
  have r : reduced (operandValue (layout c.cpu) entry.mem stage.right) := by rwa [entryMem]
  obtain ⟨out, body, written, back, sp, regs, _⟩ := run_child c stage image grants loc fresh l r
  have walk := headPath.append body
  have frame := walk.frame atStart.scope
  have effect : StageEffect (layout c.cpu) stage s.mem out.mem := by
    rw [← entryMem]
    exact written
  have first : out.reg 9 = entry.reg 9 := regs 2
  have second : out.reg 18 = entry.reg 18 := regs 3
  have dst : out.reg 19 = entry.reg 19 := regs 4
  exact ⟨out, _, walk, ⟨image, grants, loc, l, r, enteredLink, fresh, rfl⟩,
    ⟨back.trans enteredLink, first.trans ((enteredReg 9 (by decide)).trans (p.firstPointer.trans atStart.first)),
      second.trans ((enteredReg 18 (by decide)).trans (p.secondPointer.trans atStart.second)),
      dst.trans ((enteredReg 19 (by decide)).trans (p.outPointer.trans atStart.output)), sp,
      walk.keeps_placed atStart.placed, atStart.windows.transport (fun a h => walk.keeps_grant a h), frame.1,
      pool_kept c walk atStart.scope atStart.pool, fun a h => walk.keeps_grant _ (atStart.grants _ h)⟩, effect,
    ⟨(regs 5).trans ((enteredReg 20 (by decide)).trans p.projX),
      (regs 6).trans ((enteredReg 21 (by decide)).trans p.projY)⟩⟩

end Crypto.BlsG2Add.RISCV64
