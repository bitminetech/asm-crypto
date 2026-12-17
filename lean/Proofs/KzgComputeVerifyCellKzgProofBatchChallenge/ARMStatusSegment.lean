import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Baseline (Address Region)
namespace StatusSite
variable {s u : State} {base : Address} {b : Buffers} {stk : Region} {fixed : Region → Prop}

def events (c : StatusSite) (base sp word : Address) : Trace :=
  [⟨c.call.link base,base + BitVec.ofNat 64 (c.dest word).offset,sp,sp,[]⟩]

theorem events_equal (c : StatusSite) (base sp x y : Address) (ok : x = 0 ↔ y = 0) :
    c.events base sp x = c.events base sp y := by
  unfold events dest
  simp only [ok]

theorem observed (c : StatusSite) (pc : s.pc = c.call.link base) :
    c.branch.trace s = c.events base (s.sp) (statusWord s) := by
  obtain ⟨_,pos,steady,_⟩ := c.step pc
  unfold Located at pos
  rw [events,← pos,← pc]
  have stack := steady.stack
  have mk : c.branch.trace s = [⟨s.pc,(c.branch.eval s).pc,s.sp,(c.branch.eval s).sp,[]⟩] := by
    cases c with
    | commit =>
      rw [branch,Block.trace,Block.eval,Block.code,commitBad_bytes]
      rfl
    | indices =>
      rw [branch,Block.trace,Block.eval,Block.code,indicesBad_bytes]
      rfl
    | proof =>
      rw [branch,Block.trace,Block.eval,Block.code,proofBad_bytes]
      rfl
    | cell =>
      rw [branch,Block.trace,Block.eval,Block.code,cellBad_bytes]
      rfl
    | hash =>
      rw [branch,Block.trace,Block.eval,Block.code,hashBad_bytes]
      rfl
  rw [stack] at mk
  exact mk

theorem checked (c : StatusSite) (ctx : IndexMark.Context base b stk fixed s)
    (pc : s.pc = c.call.link base) :
    ctx.Checked (c.events base (s.sp) (statusWord s)) (c.branch.eval s) := by
  have obs := c.observed pc
  rw [← obs]
  apply ctx.block (c.located pc) ((c.step pc).2.2.1.status.trans ctx.live)
  rw [obs,events]
  intro e seen
  obtain rfl := List.mem_singleton.mp seen
  exact IndexMark.straight ctx.held (c.call.offset+4) (by cases c <;> decide +kernel) _ _

#print axioms events_equal
#print axioms checked
end StatusSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
