import Proofs.Secp256k1PointAffine.RISCVCallEntry

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access reg_zero reg_put)
open Crypto.RISCV64.Linked (Loaded Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (Op CodeGrants execute scalar)
open Crypto.Secp256k1.ModPow.RISCV64 (liftProduct)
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
  output : t.reg 13 = s.reg 2
  input : t.reg 10 = s.reg 18 + 64#64
  exponent : t.reg 11 = s.pc + 0x8d2#64
  pool : t.reg 12 = s.reg 21
  parentInput : t.reg 18 = s.reg 18
  parentOutput : t.reg 9 = s.reg 9
  r22 : t.reg 22 = s.reg 22
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27
  parentPool : t.reg 21 = s.reg 21
  mem : t.mem = s.mem

theorem prepare_power (s : CPU) : PowerPrepared s (powerArgumentsRun s) := by
  constructor <;> simp (config := {decide := true}) [powerArgumentsRun, powerArguments, execute,
    moveArgument, addressArgument, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_zero, reg_put, BitVec.add_assoc] <;> rfl

structure PowerEntry (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = powerBase base
  link : t.reg 1 = base + 58#64
  stack : t.reg 2 = s.reg 2
  output : t.reg 13 = s.reg 2
  input : t.reg 10 = s.reg 18 + 64#64
  exponent : t.reg 11 = base + 0x8f8#64
  pool : t.reg 12 = s.reg 21
  parentInput : t.reg 18 = s.reg 18
  parentOutput : t.reg 9 = s.reg 9
  r22 : t.reg 22 = s.reg 22
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27
  parentPool : t.reg 21 = s.reg 21
  mem : t.mem = s.mem

private theorem entry_checked {base : Addr} :
    checkFragment (imagesAt base) .wrapper 38 ((powerArguments ++ [powerJump]).map liftProduct) = true := by
  change checkFragment (imagesAt 0) .wrapper 38 ((powerArguments ++ [powerJump]).map liftProduct) = true
  decide +kernel

private theorem lifted_execute (ops : List Op) (s : CPU) :
    Crypto.X25519.Invert.RISCV64.execute (ops.map liftProduct) s = execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => exact ih (op.step s)

private theorem power_entry {base : Addr} (s t : CPU) (pc : s.pc = base + 38#64)
    (prep : PowerPrepared s t) : PowerEntry base s (powerJump.step t) := by
  have atCall : t.pc = base + 54#64 := by rw [prep.pc, pc, BitVec.add_assoc]; rfl
  have shape : powerJump.step t = { t.put 1 (t.pc + 4#64) with pc := t.pc + 74#64 } := rfl
  rw [shape]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, prep.mem⟩
  · change t.pc + 74#64 = powerBase base
    rw [atCall, BitVec.add_assoc]
    rfl
  · change (t.put 1 (t.pc + 4#64)).reg 1 = _
    simp only [reg_put, if_pos rfl, atCall, BitVec.add_assoc]
    rfl
  · change (t.put 1 (t.pc + 4#64)).reg 2 = _
    simpa (config := {decide := true}) only [reg_put] using prep.stack
  · change (t.put 1 (t.pc + 4#64)).reg 13 = _
    simpa (config := {decide := true}) only [reg_put] using prep.output
  · change (t.put 1 (t.pc + 4#64)).reg 10 = _
    simpa (config := {decide := true}) only [reg_put] using prep.input
  · change (t.put 1 (t.pc + 4#64)).reg 11 = _
    rw [reg_put]
    change t.reg 11 = _
    rw [prep.exponent, pc, BitVec.add_assoc]
    rfl
  · change (t.put 1 (t.pc + 4#64)).reg 12 = _
    simpa (config := {decide := true}) only [reg_put] using prep.pool
  · change (t.put 1 (t.pc + 4#64)).reg 18 = _
    simpa (config := {decide := true}) only [reg_put] using prep.parentInput
  · change (t.put 1 (t.pc + 4#64)).reg 9 = _
    simpa (config := {decide := true}) only [reg_put] using prep.parentOutput
  · change (t.put 1 (t.pc + 4#64)).reg 22 = _
    simpa (config := {decide := true}) only [reg_put] using prep.r22
  · change (t.put 1 (t.pc + 4#64)).reg 23 = _
    simpa (config := {decide := true}) only [reg_put] using prep.r23
  · change (t.put 1 (t.pc + 4#64)).reg 24 = _
    simpa (config := {decide := true}) only [reg_put] using prep.r24
  · change (t.put 1 (t.pc + 4#64)).reg 25 = _
    simpa (config := {decide := true}) only [reg_put] using prep.r25
  · change (t.put 1 (t.pc + 4#64)).reg 26 = _
    simpa (config := {decide := true}) only [reg_put] using prep.r26
  · change (t.put 1 (t.pc + 4#64)).reg 27 = _
    simpa (config := {decide := true}) only [reg_put] using prep.r27
  · change (t.put 1 (t.pc + 4#64)).reg 21 = _
    simpa (config := {decide := true}) only [reg_put] using prep.parentPool

private theorem lifted_last (ops : List Op) (last : Op) (s : CPU) :
    Crypto.X25519.Invert.RISCV64.execute ((ops ++ [last]).map liftProduct) s =
      last.step (execute ops s) := by
  rw [lifted_execute, Crypto.X25519.Add.RISCV64.execute_append]
  rfl

private theorem ready_power (s : CPU) : DataGrants ((powerArguments ++ [powerJump]).map liftProduct) s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

theorem enter_power {base : Addr} (s : CPU) (pc : s.pc = base + 38#64)
    (loaded : Loaded (imagesAt base) s.mem)
    (exec : CodeGrants ((imagesAt base).bytes .wrapper) base s) :
    Replay (imagesAt base) s (powerEntryEvents s) (enteredPower s) ∧ PowerEntry base s (enteredPower s) := by
  have path := fragment_replay entry_checked pc loaded exec (ready_power s)
  rw [lifted_last] at path
  exact ⟨path, power_entry s (powerArgumentsRun s) pc (prepare_power s)⟩

end Crypto.Secp256k1.PointAffine.RISCV64
