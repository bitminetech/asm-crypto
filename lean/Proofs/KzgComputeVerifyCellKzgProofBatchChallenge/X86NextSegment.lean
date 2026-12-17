import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Items
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Segment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)

namespace Iteration
variable {s t v u w z : Cpu} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}
variable {adx : Bool} {auth : Authority}
variable {stk : Region} {k : Nat}
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.Poly1305.X86_64 (localAccesses)
open Crypto.X86_64 (DataByte)
open Crypto.Kzg.CellChallenge.X86_64.Guard (Read)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def nextEvents (pc sp : Address) : Iteration → Trace
  | .commit => [(pc,commitNextOps[0],[⟨false,sp+16#64,8⟩,⟨true,sp+16#64,8⟩]),
      (pc+6#64,commitBackOps[0],[])]
  | .proof => [(pc,proofNextOps[0],[⟨false,sp+16#64,8⟩,⟨true,sp+16#64,8⟩]),
      (pc+6#64,proofBackOps[0],[])]
  | .cell => [(pc,cellNextOps[0],[⟨false,sp+16#64,8⟩,⟨true,sp+16#64,8⟩]),
      (pc+6#64,cellBackOps[0],[])]

theorem next_observation (j : Iteration) (s : Cpu) (live : s.ms = none) :
    (nextBlock j.phase).trace s = j.nextEvents s.rip (s.regs.get .rsp) := by
  cases j with
  | commit =>
    rw [phase,nextBlock,Block.trace,Block.code,commitNext_bytes,commitBack_bytes]
    simp only [nextEvents,commitNextOps,commitBackOps,List.cons_append,List.nil_append,parentTrace,observes_eq]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,step,Cpu.stopped,live,
      Cpu.readOperand,Cpu.writeOperand,Cpu.setRip,Cpu.setFlags,
      Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Value.trunc_q,Size.bytes]
  | proof =>
    rw [phase,nextBlock,Block.trace,Block.code,proofNext_bytes,proofBack_bytes]
    simp only [nextEvents,proofNextOps,proofBackOps,List.cons_append,List.nil_append,parentTrace,observes_eq]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,step,Cpu.stopped,live,
      Cpu.readOperand,Cpu.writeOperand,Cpu.setRip,Cpu.setFlags,
      Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Value.trunc_q,Size.bytes]
  | cell =>
    rw [phase,nextBlock,Block.trace,Block.code,cellNext_bytes,cellBack_bytes]
    simp only [nextEvents,cellNextOps,cellBackOps,List.cons_append,List.nil_append,parentTrace,observes_eq]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,step,Cpu.stopped,live,
      Cpu.readOperand,Cpu.writeOperand,Cpu.setRip,Cpu.setFlags,
      Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Value.trunc_q,Size.bytes]

def Writable (auth : Authority) (p : Address) :=
  ∀ z, DataByte ⟨true,p,8⟩ z → canonical z = true ∧ auth.writable z

theorem next_grants (j : Iteration) (ctx : IndexMark.Context base b stk fixed u)
    (sameCPU : Unchanged u s)
    (work : Working s b q k) : Grants ctx.auth (nextBlock j.phase).code s := by
  have inside : ∀ p, (locals s).Contains p → stk.Contains p := by
    have eq : locals s = locals u := by rw [locals,locals,sameCPU.stack]
    rw [eq]
    exact ctx.inside
  have read : Read ctx.auth (counter s) := by
    simpa [counter,locals] using ctx.rights.word work.frame.valid
      (fun p hit => .inr (.inl (inside p hit))) 16 (by change _ ≤ 24;decide)
  have write : Writable ctx.auth (counter s) := by
    rintro p ⟨i,lt,rfl⟩
    change i < 8 at lt
    apply ctx.rights.write
    apply Or.inl
    apply inside
    change (locals s).Contains ((locals s).base + BitVec.ofNat 64 16 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ work.frame.valid _ (by change _ < 24;omega)
  cases j with
  | commit =>
    rw [phase,nextBlock,Block.code,commitNext_bytes,commitBack_bytes]
    simp (config := {decide := true}) [Grants,commitNextOps,commitBackOps,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      fromReg,Ea.addr,Ea.offset,Size.bytes]
    exact ⟨read,write⟩
  | proof =>
    rw [phase,nextBlock,Block.code,proofNext_bytes,proofBack_bytes]
    simp (config := {decide := true}) [Grants,proofNextOps,proofBackOps,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      fromReg,Ea.addr,Ea.offset,Size.bytes]
    exact ⟨read,write⟩
  | cell =>
    rw [phase,nextBlock,Block.code,cellNext_bytes,cellBack_bytes]
    simp (config := {decide := true}) [Grants,cellNextOps,cellBackOps,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      fromReg,Ea.addr,Ea.offset,Size.bytes]
    exact ⟨read,write⟩

def atNext (j : Iteration) (base sp : Address) : Trace :=
  j.nextEvents (base + BitVec.ofNat 64 (nextBlock j.phase).offset) sp

theorem checked_next (j : Iteration) (ctx : IndexMark.Context base b stk fixed u)
    (sameCPU : Unchanged u s)
    (pos : Located base (nextBlock j.phase) s)
    (work : Working s b q (j.phase.filled q (k+1)))
    (cur : cursor s j.phase = BitVec.ofNat 64 k) (lt : k < j.phase.count q) (valid : BranchTargets base)
    : ReplayAt base ctx.auth s (j.atNext base (s.regs.get .rsp)) (advanceLoop s j.phase) ∧
      Allowed (ownership b stk fixed) (j.atNext base (s.regs.get .rsp)) := by
  have obs := next_observation j s work.live
  have pc := pos
  unfold Located at pc
  rw [pc] at obs
  have same : advanceLoop s j.phase = (nextBlock j.phase).eval s := by cases j <;> rfl
  rw [atNext,← obs,same]
  have live := (Working.next (p := j.phase) work cur lt pos valid).2.1.data.live
  rw [same] at live
  have code : Crypto.X86_64.FieldReplay.loaded x86Instructions base s := by
    unfold Crypto.X86_64.FieldReplay.loaded
    rw [sameCPU.memory]
    exact ctx.code
  have path := (nextBlock j.phase).replay pos code ctx.text (next_grants j ctx sameCPU work) live
  exact ⟨path,path.borrowed_accesses ctx.scope⟩

#print axioms checked_next
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
