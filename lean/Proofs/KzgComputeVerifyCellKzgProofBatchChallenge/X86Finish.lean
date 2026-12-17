import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86LeaveSafety
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Result
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.X86_64 (platformState byteView_write64)

open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrInverse.X86_64 (return_public return_grants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.X86_64 (savedReg)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Iteration (Record record)
variable {image : Crypto.Kzg.CellChallenge.X86_64.Image} {f g : Record}

structure Entered (r : Runtime base b q fixed adx auth) (x : Point) : Prop where
  loop : Iteration.AtTest r .commit 0 x
  saved : Same (byteView (saved r.start).mem) (byteView x.cpu.mem) (spill r.start)
  output : Same (byteView r.start.mem) (byteView x.cpu.mem) b.output
  fixedCPU : platformState x.cpu = platformState r.start

namespace Body
variable (h : Body r image tick x f z site) (first : Entered r x)

include h first

theorem ready : FinishReady r.start z.cpu := by
  have intact := first.saved.trans h.saved
  exact restore_saved r.entry.spill_valid intact h.active.live h.active.level
    (r.entry.regions.constantsValid _ r.entry.link) (h.active.carried.image _ r.entry.link) r.entry.target

theorem finish (k : Nat) :
    ∃ t, Segment r k z ((Block.leave site).trace z.cpu) t ∧ Result image r.start t.cpu b q fixed := by
  have frame := h.ready first
  have checked := ReturnSite.verified h.active.context r.entry frame h.atEnd
  obtain ⟨out,actual⟩ := checked.execute k
  obtain ⟨back,level,mem,live,status,regs⟩ := site.returned frame
  have running : out.ms = none := actual.same.live.trans live
  obtain ⟨t,eq,path,ok⟩ := h.active.step actual.path actual.allowed running
  have c : Coupled (ownership b (stack r.start) fixed) ((Block.leave site).eval z.cpu) t.cpu := by
    rw [eq]; exact actual.same
  have unchanged : Same (byteView z.cpu.mem) (byteView t.cpu.mem) b.output := by
    intro p hit
    rw [c.cell p (.inr (.inr (.inr hit))),Block.eval,Block.code,mem]
  have value := h.response.value first.output unchanged r.entry.regions.output ((c.regs _).trans status)
  have before := (Anchor.of_fixed image first.fixedCPU).trans h.platform
  refine ⟨t,path,Result.of_carried ok.carried value (c.pc.trans back)
    ((c.regs _).trans level) ok.live ?_ ?_⟩
  · exact before.trans (Anchor.of_fixed image path.platform)
  · exact fun i => (c.regs _).trans (regs i)

#print axioms ready
#print axioms finish
end Body
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
