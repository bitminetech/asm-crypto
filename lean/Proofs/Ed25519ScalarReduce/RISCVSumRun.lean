import Proofs.Ed25519ScalarReduce.RISCVUpperRun
import Proofs.Ed25519ScalarAdd.RISCVSerial
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

open Crypto.RISCV64 (CPU Addr Reg Instruction)
open Crypto.Poly1305.RISCV64 (Op execute scalar align_link)
open Crypto.P256.ModAdd (selectLimbs)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)

def beforeSum (s : CPU) := execute addArgs (afterUpper s)
def sumEntry (s : CPU) := CallSite.sum.op.step (beforeSum s)
def afterSum (s : CPU) := Crypto.P256.ModAdd.RISCV64.execute Crypto.Ed25519.ScalarAdd.RISCV64.code (sumEntry s)

structure SumInputs (base : Addr) (s : CPU) : Prop where
  pc : (sumEntry s).pc = base + addDelta
  returnLink : (sumEntry s).reg 1 = base + 126#64
  stack : (sumEntry s).reg 2 = (localRegion s).base
  result : (sumEntry s).reg 13 = (localRegion s).base
  left : (sumEntry s).reg 10 = (localRegion s).base + 64#64
  right : (sumEntry s).reg 11 = (localRegion s).base + 96#64
  table : (sumEntry s).reg 12 = (poolRegion base).base
  output : (sumEntry s).reg 8 = s.reg 11
  pool : (sumEntry s).reg 9 = (poolRegion base).base
  memory : (sumEntry s).mem = (afterUpper s).mem

private theorem sum_arguments_cursor (s : CPU) : (execute addArgs s).pc = s.pc + 8#64 := by
  simp (config := {decide := true}) [addArgs, move, addr, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.advance, CPU.put, BitVec.add_assoc]

attribute [local irreducible] afterUpper

theorem UpperRun.sum_inputs {base : Addr} {call : Invocation base} {answer} (upper : UpperRun base call.cpu answer) :
    SumInputs base call.cpu := by
  let s := afterUpper call.cpu
  let pre := beforeSum call.cpu
  have pc : pre.pc = base + BitVec.ofNat 64 CallSite.sum.offset := by
    have cursor : pre.pc = s.pc + 8#64 := sum_arguments_cursor s
    rw [cursor, upper.cursor]
    change base + 114#64 + 8#64 = base + 122#64
    bv_omega
  obtain ⟨target, _, memory, kept⟩ := CallSite.sum.retirement base pre pc
  have fields := add_arguments s
  have link : (sumEntry call.cpu).reg 1 = base + 126#64 := CallSite.sum.resume base pre pc
  exact ⟨target, link, (kept 2 (by decide)).trans (fields.stack.trans upper.stack),
    (kept 13 (by decide)).trans (fields.fourth.trans upper.stack),
    (kept 10 (by decide)).trans (fields.first.trans (congrArg (· + 64#64) upper.stack)),
    (kept 11 (by decide)).trans (fields.second.trans (congrArg (· + 96#64) upper.stack)),
    (kept 12 (by decide)).trans (fields.third.trans upper.pool),
    (kept 8 (by decide)).trans (fields.resultPointer.trans upper.output),
    (kept 9 (by decide)).trans (fields.modulusPointer.trans upper.pool), memory.trans fields.memory⟩

theorem Invocation.sum_inputs {base : Addr} (call : Invocation base) : SumInputs base call.cpu := by
  obtain ⟨_, upper⟩ := call.upper_run
  exact upper.sum_inputs (call := call)

structure SumRun (base : Addr) (s : CPU) : Prop where
  cursor : (afterSum s).pc = base + 126#64
  stack : (afterSum s).reg 2 = (localRegion s).base
  output : (afterSum s).reg 8 = s.reg 11
  pool : (afterSum s).reg 9 = (poolRegion base).base
  memory : let c := sumEntry s
    (afterSum s).mem = writeLimbs c.mem (c.reg 13)
      (selectLimbs (readLimbs c.mem (c.reg 10)) (readLimbs c.mem (c.reg 11)) (readLimbs c.mem (c.reg 12)))

attribute [local irreducible] sumEntry

theorem Invocation.sum_run {base : Addr} (call : Invocation base) : SumRun base call.cpu := by
  let c := sumEntry call.cpu
  let code := Crypto.Ed25519.ScalarAdd.RISCV64.code
  have args := call.sum_inputs
  have actual := Crypto.Ed25519.ScalarAdd.RISCV64.serial_effect c
  have align : (base + 126#64).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, call.codeAlign]
    decide +kernel
  have pc : (afterSum call.cpu).pc = base + 126#64 := by
    have link : c.reg 1#5 = base + 126#64 := args.returnLink
    change (Crypto.Ed25519.ScalarAdd.RISCV64.execute code c).pc = _
    rw [actual.2.1, link]
    exact align_link _ align
  have r8 : (afterSum call.cpu).reg 8 = c.reg 8 := Crypto.AES128CTR.RISCV64.run_keeps_register code c 8 (by decide +kernel)
  have r9 : (afterSum call.cpu).reg 9 = c.reg 9 := Crypto.AES128CTR.RISCV64.run_keeps_register code c 9 (by decide +kernel)
  exact ⟨pc, actual.2.2.1.trans args.stack, r8.trans args.output, r9.trans args.pool, actual.1⟩

end Crypto.Ed25519.ScalarReduce.RISCV64
