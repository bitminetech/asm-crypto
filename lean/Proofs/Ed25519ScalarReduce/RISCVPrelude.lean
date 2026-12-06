import Proofs.Ed25519ScalarReduce.RISCVInvocation

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Crypto.RISCV64 (CPU Addr Instruction Reg)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

def capture : List Op := [move 8 11, scalar (.auipc 9 4096) 4, addr 9 9 (modulusDelta - 4126) 4]
def framed (s : CPU) := execute (callerEnter 128) s
def captured (s : CPU) := execute capture (framed s)

theorem setup_shape : setup = callerEnter 128 ++ capture ++ (List.range 8).flatMap copyWord := rfl

structure Capture (base : Addr) (s out : CPU) : Prop where
  pc : out.pc = base + 38#64
  stack : out.reg 2 = (localRegion s).base
  input : out.reg 10 = s.reg 10
  result : out.reg 8 = s.reg 11
  pool : out.reg 9 = (poolRegion base).base
  memory : out.mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

private theorem capture_serial (s : CPU) :
    let out := execute capture s
    out.pc = s.pc + 10#64 ∧ out.reg 2 = s.reg 2 ∧ out.reg 10 = s.reg 10 ∧
      out.reg 8 = s.reg 11 ∧ out.reg 9 = s.pc + modulusDelta - 28#64 ∧ out.mem = s.mem := by
  constructor
  · simp (config := {decide := true}) [capture, move, addr, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      CPU.advance, CPU.put, BitVec.add_assoc]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [capture, move, addr, execute, scalar, Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
        CPU.reg, CPU.advance, CPU.put, BitVec.add_assoc]
    bv_omega

theorem Invocation.captured_fields {base : Addr} (call : Invocation base) :
    Capture base call.cpu (captured call.cpu) := by
  let s := call.cpu
  let f := framed s
  have frame := caller_enter_execution s 128
  have view := capture_serial f
  have reg (r : Reg) : f.reg r = (s.put 2#5 (reservedStack s 128)).reg r := by
    unfold CPU.reg
    rw [show f.regs = _ from frame.1]
  have stack : f.reg 2 = (localRegion s).base := by
    rw [reg, local_base]
    simp [Crypto.RISCV64.reg_put, reservedStack]
  have input : f.reg 10 = s.reg 10 := by
    rw [reg]
    simp [Crypto.RISCV64.reg_put]
  have result : f.reg 11 = s.reg 11 := by
    rw [reg]
    simp [Crypto.RISCV64.reg_put]
  have framePC : f.pc = base + 28#64 := frame.2.1.trans (congrArg (· + 28#64) call.entry)
  refine ⟨?_, view.2.1.trans stack, view.2.2.1.trans input, view.2.2.2.1.trans result, ?_,
    view.2.2.2.2.2.trans frame.2.2⟩
  · have pc := view.1.trans (congrArg (· + 10#64) framePC)
    exact pc.trans (by bv_omega)
  · have pool := view.2.2.2.2.1
    refine pool.trans ?_
    rw [framePC]
    change base + 28#64 + modulusDelta - 28#64 = base + modulusDelta
    bv_omega

end Crypto.Ed25519.ScalarReduce.RISCV64
