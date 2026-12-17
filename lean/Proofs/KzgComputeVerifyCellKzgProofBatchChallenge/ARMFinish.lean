import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMLeaveSafety
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMResult
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

open Crypto.Kzg.ComputeChallenge.ARM64 (FinishReady)
open Crypto.HMACSHA256.ARM64 (decodedEvents restore_code_events savedRegister)

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Iteration (Record record)
variable {image : Crypto.Kzg.CellChallenge.ARM64.Image} {f g : Record} {fp : BitVec 32}

structure Entered (r : Runtime base b q fixed) (x : Point) : Prop where
  loop : Iteration.AtTest r .commit 0 x
  saved : Same (saved r.start).mem x.cpu.mem (spill r.start)
  output : Same r.start.mem x.cpu.mem b.output
  fixedCPU : FixedCPU r.start x.cpu

namespace Body
variable (h : Body r image fp tick x f z site) (first : Entered r x)

include h first

theorem ready : FinishReady r.start z.cpu := by
  have intact := first.saved.trans h.saved
  exact restore_saved r.entry.spill_valid intact h.active.level r.entry.save r.entry.read

theorem finish (k : Nat) :
    ∃ t, Segment r k z ((Block.leave site).trace z.cpu) t ∧ Result image r.start t.cpu b q fixed := by
  have frame := h.ready first
  have checked := ReturnSite.verified h.active.context r.entry frame h.atEnd
  obtain ⟨out,actual⟩ := checked.execute k
  obtain ⟨back,level,mem,live,status,anchor,regs⟩ := site.returned frame
  have running : out.status = .Running := actual.same.status.trans (live.trans h.active.live)
  obtain ⟨t,eq,path,ok⟩ := h.active.step actual.path actual.allowed running
  have c : Coupled (ownership b (stack r.start) fixed) ((Block.leave site).eval z.cpu) t.cpu := by
    rw [eq]; exact actual.same
  have unchanged : Same z.cpu.mem t.cpu.mem b.output := by
    intro p hit
    rw [c.cell p (.inr (.inr (.inr hit))),Block.eval,Block.code,mem]
  have value := h.response.value first.output unchanged r.entry.regions.output ((c.regs _).trans status)
  have before := (Anchor.of_fixed image first.fixedCPU).trans h.platform
  refine ⟨t,path,Result.of_carried ok.carried value (c.pc.trans back)
    (c.stack.trans level) ok.live ?_ ?_⟩
  · exact before.trans (Anchor.of_fixed image (anchor.trans c.fixed))
  · exact fun i => (c.regs _).trans (regs i)

#print axioms ready
#print axioms finish
end Body
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
