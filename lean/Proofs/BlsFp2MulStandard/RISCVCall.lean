import Proofs.BlsFp2MulStandard.RISCVFragments

namespace Crypto.BlsFp2MulStandard.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded)
open Crypto.Poly1305.RISCV64 (scalar)

def operationImage : Operation → Image
  | .multiply => .montgomery
  | .add => .addition
  | .subtract => .subtract

theorem callee_image (site : Site) (s : CPU) :
    riscvCallee site s.pc = (operationImage site.op).addr s := by
  cases site <;> rfl

def resumeAddr (site : Site) (start : CPU) : Addr :=
  start.pc + BitVec.ofNat 64 (site.rvOffset + 4)

def actualArgs (site : Site) (s : CPU) := runDecoded (arguments site) s

def actualEntry (site : Site) (s : CPU) := (riscvOp site).step (actualArgs site s)

structure CallReady (site : Site) (start curr : CPU) : Prop where
  callee : (actualEntry site curr).pc = (operationImage site.op).addr start
  link : (actualEntry site curr).reg 1 = resumeAddr site start
  stack : (actualEntry site curr).reg 2 = curr.reg 2
  destination : (actualEntry site curr).reg 12 = resolved curr site.arguments.result
  left : (actualEntry site curr).reg 10 = resolved curr site.arguments.left
  right : (actualEntry site curr).reg 11 = resolved curr site.arguments.right
  outSaved : (actualEntry site curr).reg 9 = curr.reg 9
  leftSaved : (actualEntry site curr).reg 18 = curr.reg 18
  rightSaved : (actualEntry site curr).reg 19 = curr.reg 19
  memory : (actualEntry site curr).mem = curr.mem

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem args_pc (site : Site) (start curr : CPU)
    (sitePC : curr.pc = start.pc + BitVec.ofNat 64 (prepareOffset site)) :
    (actualArgs site curr).pc = start.pc + BitVec.ofNat 64 site.rvOffset := by
  cases site <;>
    simp (config := {decide := true}) [actualArgs, arguments, move, address, argAddress, offset, Site.arguments,
      runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.put, CPU.advance,
      sitePC, prepareOffset, Site.rvOffset, BitVec.add_assoc]

set_option maxRecDepth 16000 in
theorem args_grants (site : Site) (s : CPU) : DataGrants (arguments site) s := by
  cases site <;> simp [arguments, move, address, argAddress, offset, Site.arguments,
      DataGrants, scalar, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses]

theorem call_grants (site : Site) (s : CPU) : DataGrants [riscvOp site] s := by
  cases site <;> simp [riscvOp, call, DataGrants, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses]

def siteHeadEvents (site : Site) (s : CPU) : List (List Access) :=
  observations (arguments site) s ++ observations [riscvOp site] (actualArgs site s)

theorem enter_site {start curr : CPU} (site : Site) (placed : Placed start curr)
    (pc : curr.pc = start.pc + BitVec.ofNat 64 (prepareOffset site)) :
    Path start curr (siteHeadEvents site curr) (actualEntry site curr) ∧ CallReady site start curr := by
  let args := actualArgs site curr
  have prep : Prepared site curr args := arguments_ready site curr
  have atCall : args.pc = start.pc + BitVec.ofNat 64 site.rvOffset := args_pc site start curr pc
  have argPath : Path start curr (observations (arguments site) curr) args :=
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

theorem call_ready (site : Site) (start curr : CPU)
    (pc : curr.pc = start.pc + BitVec.ofNat 64 (prepareOffset site)) : CallReady site start curr := by
  let args := actualArgs site curr
  have prep : Prepared site curr args := arguments_ready site curr
  have atCall : args.pc = start.pc + BitVec.ofNat 64 site.rvOffset := args_pc site start curr pc
  refine ⟨(call_pc site _ _ atCall).trans (callee_image site start), ?_,
    (call_register site _ _ (by decide)).trans prep.stack,
    (call_register site _ _ (by decide)).trans prep.destination,
    (call_register site _ _ (by decide)).trans prep.left,
    (call_register site _ _ (by decide)).trans prep.right,
    (call_register site _ _ (by decide)).trans prep.resultPointer,
    (call_register site _ _ (by decide)).trans prep.leftPointer,
    (call_register site _ _ (by decide)).trans prep.rightPointer,
    (call_memory site _).trans prep.memory⟩
  change ((riscvOp site).step args).reg 1#5 = _
  rw [call_link, atCall, resumeAddr, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.BlsFp2MulStandard.RISCV64
