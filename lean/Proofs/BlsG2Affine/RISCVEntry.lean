import Proofs.BlsG2Affine.RISCVDispatch
import Proofs.BlsFp2Inverse.RISCVWindows
import Proofs.ModularAdd.RISCVAccess

namespace Crypto.BlsG2Affine.RISCV64

open Crypto.RISCV64 (CPU Reg reg_put reg_zero reg_advance)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.BlsFp6Mul.RISCV64 (move)

def savedSlots := frameSlots

def spillOp (slot : FrameSlot) : Op :=
  let off := 288 + 8 * slot.index
  .core (scalar (.store .double slot.register 2 (BitVec.ofNat 64 off)) 2)

def spill (s : CPU) (slot : FrameSlot) : CPU :=
  (spillOp slot).step s

theorem spill_regs (s : CPU) (slot : FrameSlot) : (spill s slot).regs = s.regs := rfl

theorem spills_regs (slots : List FrameSlot) (s : CPU) :
    (slots.foldl spill s).regs = s.regs := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih => rw [List.foldl_cons, ih, spill_regs]

private theorem spills_pc (slots : List FrameSlot) (s : CPU) :
    (slots.foldl spill s).pc = s.pc + BitVec.ofNat 64
      ((slots.map fun _ => (2 : Nat)).sum) := by
  induction slots generalizing s with
  | nil => simp
  | cons slot rest ih =>
    rw [List.foldl_cons, ih]
    change s.pc + BitVec.ofNat 64 2 + _ = _
    simp only [List.map_cons, List.sum_cons, BitVec.ofNat_add, BitVec.add_assoc]

theorem reserve (s : CPU) :
    (Op.core (scalar (.addi 2 2 (-400#64)) 2)).step s =
      (s.advance 2).put 2 ((layout s).workBase) := by
  simp [Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, layout, BitVec.sub_eq_add_neg]

theorem move_effect (s : CPU) (d r : Reg) :
    (move d r).step s = (s.advance 2).put d (s.reg r) := by
  simp [move, Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  rw [show s.reg 0#5 = 0#64 from reg_zero s, BitVec.zero_add]

def prologueState (s : CPU) := runDecoded enter s

theorem prologue_steps (s : CPU) :
    let reserved := (s.advance 2).put 2 ((layout s).workBase)
    let spilled := savedSlots.foldl spill reserved
    prologueState s = (move 18 10).step ((move 9 11).step spilled) := by
  change runDecoded ((Op.core (scalar (.addi 2 2 (-400#64)) 2) :: savedSlots.map spillOp) ++
    [move 9 11, move 18 10]) s = _
  unfold runDecoded
  rw [List.cons_append, List.foldl_cons, reserve, List.foldl_append, List.foldl_map]
  rfl

theorem entry_effect (s : CPU) :
    Pointers s (prologueState s) ∧ (prologueState s).pc = s.pc + 32#64 := by
  let reserved := (s.advance 2).put 2 ((layout s).workBase)
  let spilled := savedSlots.foldl spill reserved
  have eval : prologueState s = (move 18 10).step ((move 9 11).step spilled) := prologue_steps s
  have regs : ∀ r, spilled.reg r = reserved.reg r := by
    intro r
    unfold CPU.reg spilled
    rw [spills_regs]
  have pc : spilled.pc = s.pc + 28#64 := by
    unfold spilled
    rw [spills_pc]
    change s.pc + 2#64 + 26#64 = _
    rw [BitVec.add_assoc]
    rfl
  rw [eval, move_effect, move_effect]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp (config := {decide := true}) [regs, reserved, layout, reg_put, reg_advance]
  · simp (config := {decide := true}) [regs, reserved, layout, reg_put, reg_advance]
  · simp (config := {decide := true}) [regs, reserved, reg_put, reg_advance]
  · simp [Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc]

open Crypto.RISCV64 (Addr Access)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)
open Crypto.AES128CTR.RISCV64 (DataGrants data_grants_append observations)
open Crypto.HMACSHA256 (frame_base_end)

def allocation : List Op := enter.take 1
def spills : List Op := enter.drop 1
def restores : List Op := leave.take 14
def finish : List Op := leave.drop 14

theorem partitions : enter = allocation ++ spills ∧ leave = restores ++ finish := by
  decide +kernel

theorem windows :
    sizedPhaseChecked 400 [] [] allocation = true ∧
    sizedPhaseChecked 400 [] [2] spills = true ∧
    sizedPhaseChecked 400 [2] [] restores = true ∧
    sizedPhaseChecked 400 [] [] finish = true := by
  decide +kernel

private theorem pure_grants {ops : List Op} {s : CPU}
    (checked : sizedPhaseChecked 400 [] [] ops = true) : DataGrants ops s :=
  sized_phase_grants ⟨by simp, by simp⟩ checked

theorem work_base (s : CPU) : (layout s).workBase = (frame s).base + 1248#64 := by
  change s.reg 2 - 400#64 = s.reg 2 - 1648#64 + 1248#64
  bv_omega

private theorem stack_aligned {base : Addr} (c : Invocation base) : (frame c.cpu).base.toNat % 8 = 0 := by
  have finish := frame_base_end (c.cpu.reg 2) 1648 c.stackAvailable
  have align := c.stackAligned
  change (c.cpu.reg 2 - 1648#64).toNat % 8 = 0
  omega

private theorem enter_grants {base : Addr} (c : Invocation base) : DataGrants enter c.cpu := by
  rw [partitions.1, data_grants_append]
  refine ⟨pure_grants windows.1, sized_phase_grants ?_ windows.2.1⟩
  refine ⟨by simp, ?_⟩
  intro reg member off div fits
  have isStack : reg = 2 := by simpa using member
  subst reg
  have alloc : runDecoded allocation c.cpu = (c.cpu.advance 2).put 2 (layout c.cpu).workBase :=
    reserve c.cpu
  rw [alloc]
  change (Access.write (((c.cpu.advance 2).put 2 (layout c.cpu).workBase).reg 2 + BitVec.ofNat 64 off)
    .double).permitted c.cpu.mem = true
  rw [reg_put, if_neg (by decide), if_pos rfl, work_base, BitVec.add_assoc,
    ← show BitVec.ofNat 64 1248 = 1248#64 by rfl, ← BitVec.ofNat_add]
  exact Crypto.BlsFp2Inverse.RISCV64.range_write (frame_valid c) (stack_aligned c) c.writeStack _
    (by omega) (by change 1248 + off + 8 ≤ 1648; omega)

theorem enter_path {base : Addr} (c : Invocation base) :
    Replay riscvInstructions c.cpu.pc c.cpu (observations enter c.cpu) (prologueState c.cpu) :=
  fragment_replay fragments.1 (by simp) (c.mapped.code .wrapper)
    (c.mapped.grants .wrapper) (enter_grants c)

theorem leave_grants {base : Addr} (c : Invocation base) {s : CPU}
    (ctx : Context c s) (sp : s.reg 2 = (layout c.cpu).workBase) : DataGrants leave s := by
  rw [partitions.2, data_grants_append]
  refine ⟨sized_phase_grants ?_ windows.2.2.1, pure_grants windows.2.2.2⟩
  refine ⟨?_, by simp⟩
  intro reg member off div fits
  have isStack : reg = 2 := by simpa using member
  subst reg
  rw [sp, work_base, BitVec.add_assoc,
    ← show BitVec.ofNat 64 1248 = 1248#64 by rfl, ← BitVec.ofNat_add]
  apply ctx.permission
  exact Crypto.BlsFp2Inverse.RISCV64.range_read (frame_valid c) (stack_aligned c) c.readStack _
    (by omega) (by change 1248 + off + 8 ≤ 1648; omega)

theorem leave_path {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (pc : s.pc = c.cpu.pc + 132#64) (sp : s.reg 2 = (layout c.cpu).workBase) :
    Replay riscvInstructions c.cpu.pc s (observations leave s) (runDecoded leave s) :=
  fragment_replay fragments.2.2 pc (ctx.mapped.code .wrapper)
    (ctx.mapped.grants .wrapper) (leave_grants c ctx sp)

end Crypto.BlsG2Affine.RISCV64
