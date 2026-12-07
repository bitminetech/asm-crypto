import Proofs.P256PointAffine.RISCVCallEntry

namespace Crypto.P256.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access reg_zero reg_put)
open Crypto.RISCV64.Linked (Loaded Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (Op CodeGrants execute scalar)
open Crypto.P256.ModPow.RISCV64 (liftProduct)
open Crypto.P256.PointLoad.RISCV64 (moveArgument addressArgument)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations)

set_option maxRecDepth 15500
set_option maxHeartbeats 6300000

def powerArgumentsRun (s : CPU) : CPU := execute powerArguments s

def enteredPower (s : CPU) : CPU := powerJump.step (powerArgumentsRun s)

def powerEntryEvents (s : CPU) : List (List Access) :=
  observations ((powerArguments ++ [powerJump]).map liftProduct) s

structure PowerPrepared (s t : CPU) : Prop where
  pc : t.pc = s.pc + 16#64
  stack : t.reg 2 = s.reg 2
  output : t.reg 10 = s.reg 2
  input : t.reg 11 = s.reg 18 + 64#64
  exponent : t.reg 12 = s.pc + 0x8a6#64
  pool : t.reg 13 = s.reg 27
  parentInput : t.reg 18 = s.reg 18
  parentOutput : t.reg 9 = s.reg 9
  parentPool : t.reg 27 = s.reg 27
  mem : t.mem = s.mem

theorem prepare_power (s : CPU) : PowerPrepared s (powerArgumentsRun s) := by
  constructor <;> simp (config := {decide := true}) [powerArgumentsRun, powerArguments, execute,
    moveArgument, addressArgument, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_zero, reg_put, BitVec.add_assoc] <;> rfl

structure PowerEntry (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = powerBase base
  link : t.reg 1 = base + 70#64
  stack : t.reg 2 = s.reg 2
  output : t.reg 10 = s.reg 2
  input : t.reg 11 = s.reg 18 + 64#64
  exponent : t.reg 12 = base + 0x8d8#64
  pool : t.reg 13 = s.reg 27
  parentInput : t.reg 18 = s.reg 18
  parentOutput : t.reg 9 = s.reg 9
  parentPool : t.reg 27 = s.reg 27
  mem : t.mem = s.mem

private theorem entry_checked {base : Addr} :
    checkFragment (imagesAt base) .wrapper 50 ((powerArguments ++ [powerJump]).map liftProduct) = true := by
  change checkFragment (imagesAt 0) .wrapper 50 ((powerArguments ++ [powerJump]).map liftProduct) = true
  decide +kernel

private theorem lifted_execute (ops : List Op) (s : CPU) :
    Crypto.X25519.Invert.RISCV64.execute (ops.map liftProduct) s = execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => exact ih (op.step s)

attribute [local irreducible] powerArgumentsRun in
theorem enter_power {base : Addr} (s : CPU) (pc : s.pc = base + 50#64)
    (loaded : Loaded (imagesAt base) s.mem)
    (exec : CodeGrants ((imagesAt base).bytes .wrapper) base s) :
    Replay (imagesAt base) s (powerEntryEvents s) (enteredPower s) ∧ PowerEntry base s (enteredPower s) := by
  have ready : DataGrants ((powerArguments ++ [powerJump]).map liftProduct) s :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  have path := fragment_replay entry_checked pc loaded exec ready
  have output : Crypto.X25519.Invert.RISCV64.execute
      ((powerArguments ++ [powerJump]).map liftProduct) s = enteredPower s := by
    rw [lifted_execute, Crypto.X25519.Add.RISCV64.execute_append]
    unfold enteredPower powerArgumentsRun
    rfl
  rw [output] at path
  let t := powerArgumentsRun s
  have prep : PowerPrepared s t := prepare_power s
  have atCall : t.pc = base + 66#64 := by rw [prep.pc, pc, BitVec.add_assoc]; rfl
  have shape : enteredPower s = { t.put 1 (t.pc + 4#64) with pc := t.pc + 94#64 } := rfl
  refine ⟨path, ?_⟩
  rw [shape]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, prep.mem⟩
  · change t.pc + 94#64 = powerBase base
    rw [atCall, BitVec.add_assoc]
    rfl
  · change (t.put 1 (t.pc + 4#64)).reg 1 = _
    simp only [reg_put, if_pos rfl, atCall, BitVec.add_assoc]
    rfl
  · change (t.put 1 (t.pc + 4#64)).reg 2 = _
    simpa (config := {decide := true}) only [reg_put] using prep.stack
  · change (t.put 1 (t.pc + 4#64)).reg 10 = _
    simpa (config := {decide := true}) only [reg_put] using prep.output
  · change (t.put 1 (t.pc + 4#64)).reg 11 = _
    simpa (config := {decide := true}) only [reg_put] using prep.input
  · change (t.put 1 (t.pc + 4#64)).reg 12 = _
    rw [reg_put]
    change t.reg 12 = _
    rw [prep.exponent, pc, BitVec.add_assoc]
    rfl
  · change (t.put 1 (t.pc + 4#64)).reg 13 = _
    simpa (config := {decide := true}) only [reg_put] using prep.pool
  · change (t.put 1 (t.pc + 4#64)).reg 18 = _
    simpa (config := {decide := true}) only [reg_put] using prep.parentInput
  · change (t.put 1 (t.pc + 4#64)).reg 9 = _
    simpa (config := {decide := true}) only [reg_put] using prep.parentOutput
  · change (t.put 1 (t.pc + 4#64)).reg 27 = _
    simpa (config := {decide := true}) only [reg_put] using prep.parentPool

end Crypto.P256.PointAffine.RISCV64
