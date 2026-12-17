import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMScreenPair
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

namespace Screened
variable (h : Screened r tick x f z (some site))

include h

theorem ready : FinishReady r.start z.cpu := by
  have intact := h.frame.saved
  exact restore_saved r.entry.spill_valid intact h.frame.active.level r.entry.save r.entry.read

theorem finish (image : Crypto.Kzg.CellChallenge.ARM64.Image) (k : Nat) :
    ∃ t, Segment r k z ((Block.leave site).trace z.cpu) t ∧ Result image r.start t.cpu b q fixed ∧
      Same r.start.mem t.cpu.mem b.scratch := by
  have frame := h.ready
  have checked := ReturnSite.verified h.frame.active.context r.entry frame h.goal.1
  obtain ⟨out,actual⟩ := checked.execute k
  obtain ⟨back,level,mem,live,status,anchor,regs⟩ := site.returned frame
  have running : out.status = .Running := actual.same.status.trans (live.trans h.frame.active.live)
  obtain ⟨t,eq,path,ok⟩ := h.frame.active.step actual.path actual.allowed running
  have c : Coupled (ownership b (stack r.start) fixed) ((Block.leave site).eval z.cpu) t.cpu := by
    rw [eq]; exact actual.same
  have unchanged : Same z.cpu.mem t.cpu.mem b.output := by
    intro p hit
    rw [c.cell p (.inr (.inr (.inr hit))),Block.eval,Block.code,mem]
  have untouched : Same r.start.mem t.cpu.mem b.scratch := by
    refine h.frame.scratch.trans ?_
    intro p hit
    rw [c.cell p (.inr (.inr (.inl hit))),Block.eval,Block.code,mem]
  have value : Value r.start t.cpu b q := by
    refine Value.failure ?_ (h.frame.output.trans unchanged)
    have word : statusWord t.cpu = site.status (statusWord z.cpu) := (c.regs _).trans status
    rw [word]
    exact h.goal.2
  have before := Anchor.of_fixed image h.frame.fixedCPU
  refine ⟨t,path,?_,untouched⟩
  refine Result.of_carried ok.carried value (c.pc.trans back)
    (c.stack.trans level) ok.live ?_ ?_
  · exact before.trans (Anchor.of_fixed image (anchor.trans c.fixed))
  · exact fun i => (c.regs _).trans (regs i)


#print axioms finish
end Screened

structure ReturnedEarly (r : Runtime base b q fixed) (image : Crypto.Kzg.CellChallenge.ARM64.Image)
    (tick : Nat) (x : Point) (f : Record) (t : Point) : Prop where
  path : Prefix r tick x f t
  closing : ∃ g z site, Prefix r tick x g z ∧ Located base (.leave site) z.cpu ∧
    Segment r (tick + g.length) z ((Block.leave site).trace z.cpu) t ∧
    f = g ++ record ((Block.leave site).trace z.cpu)
  value : Result image r.start t.cpu b q fixed
  scratch : Same r.start.mem t.cpu.mem b.scratch
  bound : f.length ≤ 160

namespace ReturnedEarly
variable {ta tb : Nat}

theorem one (image : Crypto.Kzg.CellChallenge.ARM64.Image) (h : Screened r tick x f z (some site)) :
    ∃ t, ReturnedEarly r image tick x (f ++ record ((Block.leave site).trace z.cpu)) t := by
  obtain ⟨t,path,value,untouched⟩ := h.finish image (tick + f.length)
  refine ⟨t,h.path.next path,⟨f,z,site,h.path,h.goal.1,path,rfl⟩,value,untouched,?_⟩
  rw [List.length_append,Iteration.record_length]
  exact Nat.add_le_add h.bound (Block.trace_bound _ _)

theorem pair (image : Crypto.Kzg.CellChallenge.ARM64.Image) (level : r.top = d.top)
    (a : Screened r ta x f z (some site)) (c : Screened d tb y f t (some site))
    (link : r.start.readReg64 .lr = d.start.readReg64 .lr) :
    ∃ g u v, ReturnedEarly r image ta x g u ∧ ReturnedEarly d image tb y g v := by
  obtain ⟨u,p⟩ := one image a
  obtain ⟨v,w⟩ := one image c
  have eq := site.trace_same a.ready c.ready (a.goal.1.trans c.goal.1.symm)
    (a.frame.active.level.trans (level.trans c.frame.active.level.symm)) link
  rw [← eq] at w
  exact ⟨_,u,v,p,w⟩

#print axioms pair
end ReturnedEarly
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
