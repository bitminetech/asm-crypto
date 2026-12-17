import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVLeaveSafety
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVResult
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.KzgValidateG1.RISCV64 (Event)

open Crypto.X25519.Invert.RISCV64 (observations DataGrants)
open Crypto.Kzg.FrInverse.RISCV64 (restored_frame_observations)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.RISCV64 (Access memoryEvent)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Iteration (Record record)
variable {image : Crypto.Kzg.CellChallenge.RISCV64.Image} {f g : Record}

structure Entered (r : Runtime base b q fixed) (x : Point) : Prop where
  loop : Iteration.AtTest r .commit 0 x
  saved : Same (saved r.start).mem x.cpu.mem (spill r.start)
  output : Same r.start.mem x.cpu.mem b.output
  fixedCPU : x.cpu.reg 3#5 = r.start.reg 3#5 ∧ x.cpu.reg 4#5 = r.start.reg 4#5

namespace Body
variable (h : Body r image tick x f z site) (first : Entered r x)

include h first

theorem ready : FinishReady r.start z.cpu := by
  have intact := first.saved.trans h.saved
  exact restore_saved r.entry.spill_valid intact h.active.level r.entry.link

theorem finish (k : Nat) :
    ∃ t, Segment r k z ((Block.leave site).trace z.cpu) t ∧ Result r.start t.cpu b q fixed := by
  have frame := h.ready first
  have checked := ReturnSite.verified h.active.context r.entry frame h.atEnd
  obtain ⟨out,actual⟩ := checked.execute k
  obtain ⟨back,level,mem,status,regs,anchor⟩ := site.returned frame
  obtain ⟨t,eq,path,ok⟩ := h.active.step actual.path actual.allowed
  have c : Coupled (ownership b (stack r.start) fixed) ((Block.leave site).eval z.cpu) t.cpu := by
    rw [eq]; exact actual.same
  have unchanged : Same z.cpu.mem t.cpu.mem b.output := by
    intro p hit
    rw [c.cell p (.inr (.inr (.inr hit))),Block.eval,Block.code,mem]
  have value := h.response.value first.output unchanged r.entry.regions.output ((c.regs _).trans status)
  have before := (Anchor.of_fixed first.fixedCPU).trans h.platform
  refine ⟨t,path,Result.of_carried ok.carried value (c.pc.trans back)
    ((c.regs _).trans level) ?_ ?_⟩
  · exact before.trans ⟨(c.regs _).trans (anchor _ (by decide)),(c.regs _).trans (anchor _ (by decide))⟩
  · exact fun i => (c.regs _).trans (regs i)

#print axioms ready
#print axioms finish
end Body
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
