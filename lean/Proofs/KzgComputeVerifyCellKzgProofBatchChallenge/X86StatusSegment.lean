import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Segment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.Poly1305.X86_64 (localAccesses)
open Crypto.Baseline (Address Region)
namespace StatusSite
variable {s u : Cpu} {base : Address} {b : Buffers} {stk : Region} {fixed : Region → Prop}

def events (c : StatusSite) (base _sp _word : Address) : Trace :=
  match c with
  | .commit => [(c.call.link base,commitBadOps[0],[]),(c.call.link base + 3#64,commitBadOps[1],[])]
  | .indices => [(c.call.link base,indicesBadOps[0],[]),(c.call.link base + 3#64,indicesBadOps[1],[])]
  | .proof => [(c.call.link base,proofBadOps[0],[]),(c.call.link base + 3#64,proofBadOps[1],[])]
  | .cell => [(c.call.link base,cellBadOps[0],[]),(c.call.link base + 3#64,cellBadOps[1],[])]
  | .hash => [(c.call.link base,hashBadOps[0],[]),(c.call.link base + 3#64,hashBadOps[1],[])]

theorem events_equal (c : StatusSite) (base sp x y : Address) (_ok : x = 0 ↔ y = 0) :
    c.events base sp x = c.events base sp y := by
  rfl

theorem observed (c : StatusSite) (pc : s.rip = c.call.link base) (live : s.ms = none) :
    c.branch.trace s = c.events base (s.regs.get .rsp) (statusWord s) := by
  cases c with
  | commit =>
    rw [branch,Block.trace,Block.code,commitBad_bytes,events,← pc]
    simp only [commitBadOps,parentTrace,observes_eq]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,X86.step,Cpu.stopped,live,Cpu.readOperand,
      Cpu.getReg,Value.trunc_q,Cpu.setFlags,Cpu.setRip]
  | indices =>
    rw [branch,Block.trace,Block.code,indicesBad_bytes,events,← pc]
    simp only [indicesBadOps,parentTrace,observes_eq]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,X86.step,Cpu.stopped,live,Cpu.readOperand,
      Cpu.getReg,Value.trunc_q,Cpu.setFlags,Cpu.setRip]
  | proof =>
    rw [branch,Block.trace,Block.code,proofBad_bytes,events,← pc]
    simp only [proofBadOps,parentTrace,observes_eq]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,X86.step,Cpu.stopped,live,Cpu.readOperand,
      Cpu.getReg,Value.trunc_q,Cpu.setFlags,Cpu.setRip]
  | cell =>
    rw [branch,Block.trace,Block.code,cellBad_bytes,events,← pc]
    simp only [cellBadOps,parentTrace,observes_eq]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,X86.step,Cpu.stopped,live,Cpu.readOperand,
      Cpu.getReg,Value.trunc_q,Cpu.setFlags,Cpu.setRip]
  | hash =>
    rw [branch,Block.trace,Block.code,hashBad_bytes,events,← pc]
    simp only [hashBadOps,parentTrace,observes_eq]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,X86.step,Cpu.stopped,live,Cpu.readOperand,
      Cpu.getReg,Value.trunc_q,Cpu.setFlags,Cpu.setRip]

theorem checked (c : StatusSite) (ctx : IndexMark.Context base b stk fixed s)
    (pc : s.rip = c.call.link base) (live : s.ms = none) (valid : BranchTargets base) :
    ctx.Checked (c.events base (s.regs.get .rsp) (statusWord s)) (c.branch.eval s) := by
  have obs := c.observed pc live
  rw [← obs]
  apply ctx.block (c.located pc) _ (c.step pc live valid).2.2.1.live
  cases c with
  | commit =>
    rw [branch,Block.code,commitBad_bytes]
    simp (config := {decide := true}) [Grants,commitBadOps,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]
  | indices =>
    rw [branch,Block.code,indicesBad_bytes]
    simp (config := {decide := true}) [Grants,indicesBadOps,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]
  | proof =>
    rw [branch,Block.code,proofBad_bytes]
    simp (config := {decide := true}) [Grants,proofBadOps,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]
  | cell =>
    rw [branch,Block.code,cellBad_bytes]
    simp (config := {decide := true}) [Grants,cellBadOps,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]
  | hash =>
    rw [branch,Block.code,hashBad_bytes]
    simp (config := {decide := true}) [Grants,hashBadOps,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]

#print axioms events_equal
#print axioms checked
end StatusSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
