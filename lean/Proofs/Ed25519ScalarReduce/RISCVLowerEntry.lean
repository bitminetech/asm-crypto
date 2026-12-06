import Proofs.Ed25519ScalarReduce.RISCVCopied

namespace Crypto.Ed25519.ScalarReduce.RISCV64
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Poly1305.RISCV64

def beforeLower (s : CPU) := execute mulLowerArgs (copied s)
def lowerEntry (s : CPU) := CallSite.lowerProduct.op.step (beforeLower s)

structure LowerInputs (base : Addr) (s : CPU) : Prop where
  pc : (lowerEntry s).pc = base + mulDelta
  returnLink : (lowerEntry s).reg 1 = base + 100#64
  stack : (lowerEntry s).reg 2 = (localRegion s).base
  left : (lowerEntry s).reg 10 = (localRegion s).base
  right : (lowerEntry s).reg 11 = (poolRegion base).base + 72#64
  table : (lowerEntry s).reg 12 = (poolRegion base).base
  result : (lowerEntry s).reg 13 = (localRegion s).base + 64#64
  output : (lowerEntry s).reg 8 = s.reg 11
  pool : (lowerEntry s).reg 9 = (poolRegion base).base
  memory : (lowerEntry s).mem = (copied s).mem

private theorem lower_arguments_cursor (s : CPU) : (execute mulLowerArgs s).pc = s.pc + 10#64 := by
  simp (config := {decide := true}) [mulLowerArgs, move, addr, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.advance, CPU.put, BitVec.add_assoc]

attribute [local irreducible] copied captured

theorem Invocation.lower_inputs {base : Addr} (call : Invocation base) : LowerInputs base call.cpu := by
  let s := copied call.cpu
  let pre := beforeLower call.cpu
  obtain ⟨copiedPC, copiedStack, copiedOutput, copiedPool⟩ := call.snapshot_registers
  have pc : pre.pc = base + BitVec.ofNat 64 CallSite.lowerProduct.offset := by
    have cursor : pre.pc = s.pc + 10#64 := lower_arguments_cursor s
    rw [cursor, copiedPC]
    change base + 86#64 + 10#64 = base + 96#64
    bv_omega
  obtain ⟨target, _, memory, kept⟩ := CallSite.lowerProduct.retirement base pre pc
  have fields := mulLower_arguments s
  have link : (lowerEntry call.cpu).reg 1 = base + 100#64 := CallSite.lowerProduct.resume base pre pc
  exact ⟨target, link, (kept 2 (by decide)).trans (fields.stack.trans copiedStack),
    (kept 10 (by decide)).trans (fields.first.trans copiedStack),
    (kept 11 (by decide)).trans (fields.second.trans (congrArg (· + 72) copiedPool)),
    (kept 12 (by decide)).trans (fields.third.trans copiedPool),
    (kept 13 (by decide)).trans (fields.fourth.trans (congrArg (· + 64) copiedStack)),
    (kept 8 (by decide)).trans (fields.resultPointer.trans copiedOutput),
    (kept 9 (by decide)).trans (fields.modulusPointer.trans copiedPool), memory.trans fields.memory⟩

end Crypto.Ed25519.ScalarReduce.RISCV64
