import Proofs.P256ModPow.RISCVProducts
import Proofs.HMACSHA256.RISCV64Frame

namespace Crypto.P256.ModPow.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.HMACSHA256.RISCV64 (HmacRoutine enterCode returnCode enteredFrame restoredFrame runOps runRange
  enter_frame return_frame entered_decoded returned_decoded enteredFrame_reg enteredFrame_sp enteredFrame_pc)

def liftFrame (op : Crypto.HMACSHA256.RISCV64.Op) : Op := .core (.core (.core (.core op)))

private theorem run_frame (ops : List Crypto.HMACSHA256.RISCV64.Op) (s : CPU) :
    run (ops.map liftFrame) s = runOps ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change run (tail.map liftFrame) (op.step s) = runOps tail (op.step s)
    exact ih _

def spill : List Op := scalar (.addi 2 2 (-176#64)) 2 :: saves

def unspill : List Op := restores ++ [scalar (.addi 2 2 176) 2, scalar .ret 2]

theorem spill_matches : spill = (enterCode .entry).map liftFrame := by decide +kernel

theorem unspill_matches : unspill = (returnCode .entry).map liftFrame := by decide +kernel

theorem spill_effect (s : CPU) : run spill s = enteredFrame .entry s := by
  rw [spill_matches, run_frame]
  have checked := enter_frame .entry s
  simpa only [runRange, entered_decoded, Option.map_some, Option.some.injEq] using checked

theorem unspill_effect (s : CPU) : run unspill s = restoredFrame .entry s := by
  rw [unspill_matches, run_frame]
  have checked := return_frame .entry s
  simpa only [runRange, returned_decoded, Option.map_some, Option.some.injEq] using checked

def argumentMoves : List Op := [move 9 10, move 18 12, move 19 13]

def opened (s : CPU) : CPU := run (spill ++ argumentMoves) s

theorem entry_split : enter = (spill ++ argumentMoves) ++ copyWords 2 11 0 0 4 2 ++
    copyWords 2 19 32 40 4 2 ++ [scalar (.addi 20 0 255) 4] := rfl

theorem exit_split : leave = copyWords 9 2 0 32 2 4 ++ unspill := rfl

structure Opened (s t : CPU) : Prop where
  stack : t.reg 2 = s.reg 2 - 176#64
  memory : t.mem = (enteredFrame .entry s).mem
  pc : t.pc = s.pc + 34#64
  result : t.reg 9 = s.reg 10
  source : t.reg 11 = s.reg 11
  exponent : t.reg 18 = s.reg 12
  table : t.reg 19 = s.reg 13

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem opened_effect (s : CPU) : Opened s (opened s) := by
  unfold opened
  rw [show run (spill ++ argumentMoves) s = run argumentMoves (run spill s) from List.foldl_append, spill_effect]
  have stack := enteredFrame_sp .entry s
  have clock := enteredFrame_pc .entry s
  have dst := enteredFrame_reg .entry s 10#5 (by decide)
  have src := enteredFrame_reg .entry s 11#5 (by decide)
  have exp := enteredFrame_reg .entry s 12#5 (by decide)
  have mod := enteredFrame_reg .entry s 13#5 (by decide)
  constructor <;> simp (config := {decide := true}) [argumentMoves, run, move, scalar, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    stack, clock, dst, src, exp, mod, HmacRoutine.frameSize, BitVec.add_assoc]
  all_goals exact Crypto.RISCV64.reg_zero _

end Crypto.P256.ModPow.RISCV64
