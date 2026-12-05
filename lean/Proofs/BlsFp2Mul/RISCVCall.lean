import Proofs.BlsFp2Mul.RISCVInvocation

namespace Crypto.BlsFp2Mul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded)
open Crypto.Poly1305.RISCV64 (scalar)

def operationImage : Operation → Image
  | .multiply => .montgomery
  | .add => .addition
  | .subtract => .subtract

theorem callee_image (site : CallSite) (s : CPU) :
    riscvCallee site s.pc = (operationImage site.operation).addr s := by
  cases site <;> rfl

def resumeAddr (site : CallSite) (start : CPU) : Addr :=
  start.pc + BitVec.ofNat 64 (site.riscvOffset + 4)

def actualArgs (site : CallSite) (s : CPU) := runDecoded (operationArgs site) s

def actualEntry (site : CallSite) (s : CPU) := (riscvOp site).step (actualArgs site s)

structure CallReady (site : CallSite) (start curr : CPU) : Prop where
  callee : (actualEntry site curr).pc = (operationImage site.operation).addr start
  link : (actualEntry site curr).reg 1 = resumeAddr site start
  stack : (actualEntry site curr).reg 2 = curr.reg 2
  destination : (actualEntry site curr).reg 10 = resolved curr site.arguments.destination
  left : (actualEntry site curr).reg 11 = resolved curr site.arguments.left
  right : (actualEntry site curr).reg 12 = resolved curr site.arguments.right
  outSaved : (actualEntry site curr).reg 9 = curr.reg 9
  leftSaved : (actualEntry site curr).reg 18 = curr.reg 18
  rightSaved : (actualEntry site curr).reg 19 = curr.reg 19
  memory : (actualEntry site curr).mem = curr.mem

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem args_pc (site : CallSite) (start curr : CPU)
    (sitePC : curr.pc = start.pc + BitVec.ofNat 64 (prepareOffset site)) :
    (actualArgs site curr).pc = start.pc + BitVec.ofNat 64 site.riscvOffset := by
  cases site <;>
    simp (config := {decide := true}) [actualArgs, operationArgs, firstMulArgs, secondMulArgs, leftAddArgs,
      rightAddArgs, crossMulArgs, crossSub0Args, crossSub1Args, realSubArgs, move, address,
      runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.put, CPU.advance,
      sitePC, prepareOffset, CallSite.riscvOffset, BitVec.add_assoc]

set_option maxRecDepth 16000 in
theorem args_grants (site : CallSite) (s : CPU) : DataGrants (operationArgs site) s := by
  cases site <;> simp [operationArgs, firstMulArgs, secondMulArgs, leftAddArgs,
      rightAddArgs, crossMulArgs, crossSub0Args, crossSub1Args, realSubArgs, move, address,
      DataGrants, scalar, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses]

theorem call_grants (site : CallSite) (s : CPU) : DataGrants [riscvOp site] s := by
  cases site <;> simp [riscvOp, call, DataGrants, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses]

def siteHeadEvents (site : CallSite) (s : CPU) : List (List Access) :=
  observations (operationArgs site) s ++ observations [riscvOp site] (actualArgs site s)

theorem enter_site {start curr : CPU} (site : CallSite) (placed : Placed start curr)
    (pc : curr.pc = start.pc + BitVec.ofNat 64 (prepareOffset site)) :
    Path start curr (siteHeadEvents site curr) (actualEntry site curr) ∧ CallReady site start curr := by
  let args := actualArgs site curr
  have prep : Prepared site curr args := arguments_ready site curr
  have atCall : args.pc = start.pc + BitVec.ofNat 64 site.riscvOffset := args_pc site start curr pc
  have argPath : Path start curr (observations (operationArgs site) curr) args :=
    Path.one placed .wrapper (call_fragments site).1 pc (args_grants site curr)
  have jump := Path.one (argPath.keeps_placed placed) .wrapper (call_fragments site).2 atCall (call_grants site args)
  have path : Path start curr (siteHeadEvents site curr) (actualEntry site curr) := argPath.append jump
  refine ⟨path, ⟨(call_pc site _ _ atCall).trans (callee_image site start), ?_,
    (call_register site _ _ (by decide)).trans prep.stack,
    (call_register site _ _ (by decide)).trans prep.destination,
    (call_register site _ _ (by decide)).trans prep.left,
    (call_register site _ _ (by decide)).trans prep.right,
    (call_register site _ _ (by decide)).trans prep.resultPointer,
    (call_register site _ _ (by decide)).trans prep.leftPointer,
    (call_register site _ _ (by decide)).trans prep.rightPointer,
    (call_memory site _).trans prep.memory⟩⟩
  change ((riscvOp site).step args).reg 1#5 = _
  rw [call_link, atCall, resumeAddr, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.BlsFp2Mul.RISCV64
