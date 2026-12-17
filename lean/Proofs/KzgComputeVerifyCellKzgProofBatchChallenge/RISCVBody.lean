import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVSuccessPair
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

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.CellChallenge.RISCV64
open Crypto.Kzg.CellChallenge.RISCV64.Qualified
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.RISCV64.Image}

open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

structure ChildImages (r : Runtime base b q fixed) (image : Crypto.Kzg.CellChallenge.RISCV64.Image) : Prop where
  indices : IndexImage r
  hash : DigestImage r image
  encoder : EncoderImage r

inductive Response (b : Buffers) (q : Request) (x u : CPU) (site : ReturnSite) : Prop
  | failure (exactStatus : reference b.scratch.bytes q = (site.status (statusWord u),none))
      (unchanged : Same x.mem u.mem b.output)
  | output (exactValue : reference b.scratch.bytes q =
      (site.status (statusWord u),some (toLE 32 (readLimbs u.mem b.challenge).value)))

inductive BodyPath (r : Runtime base b q fixed) (image : Crypto.Kzg.CellChallenge.RISCV64.Image)
    (tick : Nat) (x : Point) : Record → Point → Prop
  | stop {f z} (validation : Route r tick x f z) : BodyPath r image tick x f z
  | run {f g y z} (validation : Route r tick x f y)
      (hashing : Success r image (tick + f.length) y g z) :
      BodyPath r image tick x (f ++ g) z

noncomputable def bodyBudget (r : Runtime base b q fixed) (image : Crypto.Kzg.CellChallenge.RISCV64.Image) :=
  validationBudget q + successBudget image base r.top b q

structure Body (r : Runtime base b q fixed) (image : Crypto.Kzg.CellChallenge.RISCV64.Image)
    (tick : Nat) (x : Point) (f : Record) (z : Point) (site : ReturnSite) : Prop where
  path : BodyPath r image tick x f z
  active : Active r z
  saved : Same x.cpu.mem z.cpu.mem (spill r.start)
  platform : Anchor x.cpu z.cpu
  atEnd : Located base (.leave site) z.cpu
  response : Response b q x.cpu z.cpu site
  bound : f.length ≤ bodyBudget r image

namespace Body
variable {site : ReturnSite}

theorem safe (h : Body r image tick x f z site) : Iteration.Safe (ownership b (stack r.start) fixed) f := by
  cases h.path with
  | stop path => exact path.safe
  | run path run =>
    intro e hit
    exact (List.mem_append.mp hit).elim (path.safe e) (run.safe e)

theorem reject (path : Leg r tick x f z) (bound : f.length ≤ validationBudget q)
    (pos : Located base (.leave site) z.cpu)
    (result : reference b.scratch.bytes q = (site.status (statusWord z.cpu),none)) :
    Body r image tick x f z site :=
  ⟨.stop path.path,path.active,path.held.spills,Anchor.of_fixed path.held.platform,
    pos,.failure result path.held.output,bound.trans (Nat.le_add_right _ _)⟩

theorem accept (path : Leg r tick x f y) (bound : f.length ≤ validationBudget q)
    (done : Success r image (tick + f.length) y g z) :
    Body r image tick x (f ++ g) z .success := by
  refine ⟨.run path.path done,done.active,path.held.spills.trans done.saved,
    (Anchor.of_fixed path.held.platform).trans done.platform,done.site,.output ?_,?_⟩
  · have h := done.value
    rw [done.status] at h
    exact h
  · rw [List.length_append];exact Nat.add_le_add bound done.bound

theorem pair (level : r.top = d.top) (lm : ChildImages r image) (rm : ChildImages d image)
    (mapped : b.scratch.bytes ≤ 2^62)
    (ta tb : Nat) (a : Iteration.AtTest r .commit 0 x) (c : Iteration.AtTest d .commit 0 y)
    : ∃ f z t site, Body r image ta x f z site ∧ Body d image tb y f t site := by
  obtain ⟨f,u,v,ran,res⟩ := ValidationRun.pair level lm.indices rm.indices ta tb a c
  rcases res with ⟨site,pos,loc,l,r'⟩|⟨good,ready⟩
  · exact ⟨f,u,v,site,reject ran.left ran.bound pos l,reject ran.right ran.bound loc r'⟩
  have fit := ready.1.ready
  obtain ⟨entries,tr⟩ := good.transcript fit (transcript_fits q _ fit.capacity mapped)
  obtain ⟨g,z,t,p,q'⟩ := Success.pair level lm.hash rm.hash lm.encoder rm.encoder
    (ta + f.length) (tb + f.length) ran.left.active ran.right.active tr ready
  exact ⟨_,z,t,.success,accept ran.left ran.bound p,accept ran.right ran.bound q'⟩

#print axioms safe
#print axioms pair
end Body
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
