import Proofs.KzgBlobToKzgCommitment.X86LincombPath
import Proofs.KzgProofImpl.X86ArgPath
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord)

open Crypto.Kzg.BlobToKzgCommitment.X86_64 (observe_headers observe_arguments header_generic headerEvents
  argumentEvents observations observations_append)
open Crypto.Poly1305.X86_64 (move_effect execute_append)
open Crypto.Kzg.Challenge.X86_64 (lea_q)
open Crypto.BlsG1Mul.Standard.X86_64 (observes_eq)
theorem trace_args (s : Cpu) : parentTrace linearArgs s = observations linearArgs s := by
  rw [linearArgs_bytes]
  simp only [linearArgsOps,parentTrace,observations,Crypto.HMACSHA256.X86_64.rangeEvents,observes_eq]
  rfl

def allocation (p : Val) : List Event :=
  [(p,Crypto.Poly1305.X86_64.move .rdi .r14,[]),
   (p + 3#64,⟨.lea .q .rsi {base := some .rbx},3⟩,[]),
   (p + 6#64,⟨.lea .q .rdx {base := some .r13,disp := 524288},7⟩,[]),
   (p + 13#64,⟨.mov .d (.reg .rcx) (.imm 4096),5⟩,[]),
   (p + 18#64,⟨.lea .q .r8 {base := some .r13,disp := 655360},7⟩,[])]

theorem linear_events (s : Cpu) (live : s.ms = none) :
    parentTrace linearArgs s = (allocation s.rip ++ headerEvents (s.rip+25#64)
      (s.regs.get .r13 + 655360#64) (s.regs.get .r13 + 655368#64)) ++ argumentEvents (s.rip+43#64) := by
  have a : observations allocate s = allocation s.rip := by
    simp only [allocate,observations,Crypto.HMACSHA256.X86_64.rangeEvents]
    rw [move_effect _ .rdi .r14 live,lea_q _ .rsi _ _ _ (by exact live),lea_q _ .rdx _ _ _ (by exact live),
      step_mov_reg_imm _ _ _ (by exact live)]
    simp only [BitVec.add_assoc]
    rfl
  have n : (allocated s).regs.get .rcx = 4096#64 := by simp (config := {decide := true}) [allocated,Regs.get_set_ne]
  have ok : (allocated s).ms = none := by simp only [allocated,live]
  have r := header_generic _ ok n
  rw [trace_args,linear_split,observations_append,observations_append,execute_append,allocate_effect s live,
    a,observe_headers _ ok n,observe_arguments _ r.2.2.2,r.2.2.1]
  simp only [allocated,Regs.get_set_same,BitVec.add_assoc]
  rfl

theorem header_public (h : Running c s) (g : Running d t) (same : Public c d)
    (a : Initialized c.entry s) (b : Initialized d.entry t)
    (p : s.rip = c.base + 48#64) (q : t.rip = d.base + 48#64) :
    parentTrace header s = parentTrace header t ∧ (parentTrace header s).length ≤ 20 := by
  have pc : s.rip = t.rip := by rw [p,q,same.base]
  have sp : s.regs.get .rsp = t.regs.get .rsp := h.regs.stack.trans ((congrArg Stack.low same.stack).trans g.regs.stack.symm)
  have work : s.regs.get .r13 = t.regs.get .r13 := h.regs.work.trans ((congrArg Request.work same.req).trans g.regs.work.symm)
  have addr : s.regs.get .rdx = t.regs.get .rdx := by
    rw [show s.regs.get .rdx = c.req.length.base from a.third,show t.regs.get .rdx = d.req.length.base from b.third,same.req]
  simp (config := {decide := true}) (disch := first | rfl | decide | exact h.live | exact g.live) [header,setupOps,parentTrace,pc,sp,addr,Regs.get_set_ne,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,step_add_reg_reg,step_mov_reg_mem,step_shift_reg_nonzero,step_mov_reg_reg,step_lea,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes]
  all_goals repeat first | rfl | constructor

theorem domainArgs_public (h : Running c s) (g : Running d t) (same : Public c d)
    (p : s.rip = c.base + 60#64) (q : t.rip = d.base + 60#64) :
    parentTrace domainArgs s = parentTrace domainArgs t ∧ (parentTrace domainArgs s).length ≤ 20 := by
  have pc : s.rip = t.rip := by rw [p,q,same.base]
  have sp : s.regs.get .rsp = t.regs.get .rsp := h.regs.stack.trans ((congrArg Stack.low same.stack).trans g.regs.stack.symm)
  have work : s.regs.get .r13 = t.regs.get .r13 := h.regs.work.trans ((congrArg Request.work same.req).trans g.regs.work.symm)
  simp (config := {decide := true}) (disch := first | rfl | decide | exact h.live | exact g.live) [domainArgs_bytes,domainArgsOps,parentTrace,pc,sp,work,Regs.get_set_ne,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,step_add_reg_reg,step_mov_reg_mem,step_shift_reg_nonzero,step_mov_reg_reg,step_lea,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes]
  all_goals repeat first | rfl | constructor

theorem hitArgs_public (h : Running c s) (g : Running d t) (same : Public c d)
    (p : s.rip = c.base + 242#64) (q : t.rip = d.base + 242#64) :
    parentTrace hitArgs s = parentTrace hitArgs t ∧ (parentTrace hitArgs s).length ≤ 20 := by
  have pc : s.rip = t.rip := by rw [p,q,same.base]
  have sp : s.regs.get .rsp = t.regs.get .rsp := h.regs.stack.trans ((congrArg Stack.low same.stack).trans g.regs.stack.symm)
  have work : s.regs.get .r13 = t.regs.get .r13 := h.regs.work.trans ((congrArg Request.work same.req).trans g.regs.work.symm)
  simp (config := {decide := true}) (disch := first | rfl | decide | exact h.live | exact g.live) [hitArgs_bytes,hitArgsOps,parentTrace,pc,sp,work,Regs.get_set_ne,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,step_add_reg_reg,step_mov_reg_mem,step_shift_reg_nonzero,step_mov_reg_reg,step_lea,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes]
  all_goals repeat first | rfl | constructor

theorem linearArgs_public (h : Running c s) (g : Running d t) (same : Public c d)
    (p : s.rip = c.base + 351#64) (q : t.rip = d.base + 351#64) :
    parentTrace linearArgs s = parentTrace linearArgs t ∧ (parentTrace linearArgs s).length ≤ 20 := by
  have pc : s.rip = t.rip := by rw [p,q,same.base]
  have sp : s.regs.get .rsp = t.regs.get .rsp := h.regs.stack.trans ((congrArg Stack.low same.stack).trans g.regs.stack.symm)
  have work : s.regs.get .r13 = t.regs.get .r13 := h.regs.work.trans ((congrArg Request.work same.req).trans g.regs.work.symm)
  rw [linear_events _ h.live,linear_events _ g.live,pc,work];simp [allocation,headerEvents,argumentEvents]

end Crypto.Kzg.ProofImpl.X86_64
