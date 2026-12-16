import Proofs.KzgEvaluate.X86CallPath

namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)

variable {c d : Context} {s t : Cpu} {k : Site} {i : Nat}


theorem call_public (adx : Bool) (k : Site) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    callEvents adx k s = callEvents adx k t ∧ (callEvents adx k s).length ≤ 7 := by
  have control : (prepared adx k s).rip = (prepared adx k t).rip :=
    (prepare_effect adx k s ls).2.2.2.1.trans (by rw [pc];exact (prepare_effect adx k t lt).2.2.2.1.symm)
  have stack : (prepared adx k s).regs.get .rsp = (prepared adx k t).regs.get .rsp :=
    (prepare_effect adx k s ls).2.2.2.2.1.trans (sp.trans (prepare_effect adx k t lt).2.2.2.2.1.symm)
  rw [callEvents,callEvents,control,stack]
  cases k <;> simp (config := {decide := true}) (disch := first | rfl | decide | exact ls | exact lt) [arguments,subArgs_bytes,subArgsOps,batchArgs_bytes,batchArgsOps,scaleArgs_bytes,scaleArgsOps,weightArgs_bytes,weightArgsOps,addArgs_bytes,addArgsOps,powerArgs_bytes,powerArgsOps,minusArgs_bytes,minusArgsOps,factorArgs_bytes,factorArgsOps,finishArgs_bytes,finishArgsOps,
    parentTrace,pc,sp,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,step_add_reg_reg,step_mov_reg_mem,step_shift_reg_nonzero,step_mov_reg_reg,step_lea,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes]
  all_goals repeat first | rfl | constructor

end Crypto.Kzg.Evaluate.X86_64
