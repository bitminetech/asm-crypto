import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Segment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Items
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
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.Poly1305.X86_64 (localAccesses)
open Crypto.Kzg.CellChallenge.X86_64.Guard (Read)
variable {stk : Region} {k : Nat}

def testEvents (pc sp : Address) : Iteration → Trace
  | .commit => [(pc,commitTestOps[0],[⟨false,sp+16#64,8⟩]),
      (pc+5#64,commitTestOps[1],[⟨false,sp,8⟩]),
      (pc+9#64,commitExitOps[0],[]) ]
  | .proof => [(pc,proofTestOps[0],[⟨false,sp+16#64,8⟩]),
      (pc+5#64,proofTestOps[1],[⟨false,sp+8#64,8⟩]),
      (pc+10#64,proofExitOps[0],[]) ]
  | .cell => [(pc,cellTestOps[0],[⟨false,sp+16#64,8⟩]),
      (pc+5#64,cellTestOps[1],[⟨false,sp+8#64,8⟩]),
      (pc+10#64,cellExitOps[0],[]) ]

theorem test_observation (h : AtHead s b q j.phase k) :
    (testBlock j.phase).trace s = j.testEvents s.rip (s.regs.get .rsp) := by
  have live := h.data.live
  cases j with
  | commit =>
    rw [phase,testBlock,Block.trace,Block.code,commitTest_bytes,commitExit_bytes]
    simp only [testEvents,commitTestOps,commitExitOps,List.cons_append,List.nil_append,parentTrace,observes_eq]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,step,Cpu.stopped,live,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,Cpu.setRip,
      Cpu.readMem,Size.bytes,Cpu.writeOperand,Cpu.setReg,Value.writeView_q,Regs.get_set_ne,BitVec.add_assoc]
  | proof =>
    rw [phase,testBlock,Block.trace,Block.code,proofTest_bytes,proofExit_bytes]
    simp only [testEvents,proofTestOps,proofExitOps,List.cons_append,List.nil_append,parentTrace,observes_eq]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,step,Cpu.stopped,live,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,Cpu.setRip,
      Cpu.readMem,Size.bytes,Cpu.writeOperand,Cpu.setReg,Value.writeView_q,Regs.get_set_ne,BitVec.add_assoc]
  | cell =>
    rw [phase,testBlock,Block.trace,Block.code,cellTest_bytes,cellExit_bytes]
    simp only [testEvents,cellTestOps,cellExitOps,List.cons_append,List.nil_append,parentTrace,observes_eq]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,step,Cpu.stopped,live,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,Cpu.setRip,
      Cpu.readMem,Size.bytes,Cpu.writeOperand,Cpu.setReg,Value.writeView_q,Regs.get_set_ne,BitVec.add_assoc]

theorem test_grants (ctx : IndexMark.Context base b stk fixed s) (h : AtHead s b q j.phase k) :
    Grants ctx.auth (testBlock j.phase).code s := by
  have live := h.data.live
  have word := ctx.rights.word h.data.frame.valid
    (fun p hit => .inr (.inl (ctx.inside p hit)))
  have readIndex : Read ctx.auth (s.regs.get .rsp + 16#64) := by
    simpa [locals] using word 16 (by change _ ≤ 24;decide)
  cases j with
  | commit =>
    have count : Read ctx.auth (s.regs.get .rsp) := by
      simpa [locals] using word 0 (by change _ ≤ 24;decide)
    rw [phase,testBlock,Block.code,commitTest_bytes,commitExit_bytes]
    simp (config := {decide := true}) [Grants,commitTestOps,commitExitOps,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      fromReg,Ea.addr,Ea.offset,Size.bytes,step,Cpu.stopped,live,Cpu.setReg,Cpu.writeOperand,
      Value.writeView_q,Regs.get_set_ne]
    exact ⟨readIndex,count⟩
  | proof =>
    have count : Read ctx.auth (s.regs.get .rsp + 8#64) := by
      simpa [locals] using word 8 (by change _ ≤ 24;decide)
    rw [phase,testBlock,Block.code,proofTest_bytes,proofExit_bytes]
    simp (config := {decide := true}) [Grants,proofTestOps,proofExitOps,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      fromReg,Ea.addr,Ea.offset,Size.bytes,step,Cpu.stopped,live,Cpu.setReg,Cpu.writeOperand,
      Value.writeView_q,Regs.get_set_ne]
    exact ⟨readIndex,count⟩
  | cell =>
    have count : Read ctx.auth (s.regs.get .rsp + 8#64) := by
      simpa [locals] using word 8 (by change _ ≤ 24;decide)
    rw [phase,testBlock,Block.code,cellTest_bytes,cellExit_bytes]
    simp (config := {decide := true}) [Grants,cellTestOps,cellExitOps,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      fromReg,Ea.addr,Ea.offset,Size.bytes,step,Cpu.stopped,live,Cpu.setReg,Cpu.writeOperand,
      Value.writeView_q,Regs.get_set_ne]
    exact ⟨readIndex,count⟩

def atTest (j : Iteration) (base sp : Address) (_q : Request) (_k : Nat) : Trace :=
  j.testEvents (base + BitVec.ofNat 64 (testBlock j.phase).offset) sp

theorem checked_test (ctx : IndexMark.Context base b stk fixed s) (h : AtHead s b q j.phase k)
    (pos : Located base (testBlock j.phase) s) (valid : BranchTargets base) :
    ctx.Checked (j.atTest base (s.regs.get .rsp) q k) (compareCount s j.phase) := by
  have obs := test_observation h
  have pc := pos
  unfold Located at pc
  rw [pc] at obs
  have same : compareCount s j.phase = (testBlock j.phase).eval s := by cases j <;> rfl
  rw [atTest,← obs,same]
  apply ctx.block pos (test_grants ctx h)
  rw [← same]
  exact (h.compare (compare_target valid pos)).stable.live

#print axioms checked_test
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
