import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86SuccessPair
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

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.CellChallenge.X86_64
open Crypto.Kzg.CellChallenge.X86_64.Guard
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.X86_64.Image}

open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

structure ChildImages (r : Runtime base b q fixed adx auth) (image : Crypto.Kzg.CellChallenge.X86_64.Image) : Prop where
  indices : IndexImage r
  hash : DigestImage r image
  encoder : EncoderImage r

inductive Response (b : Buffers) (q : Request) (x u : Cpu) (site : ReturnSite) : Prop
  | failure (exactStatus : reference b.scratch.bytes q = (site.status (statusWord u),none))
      (unchanged : Same (byteView x.mem) (byteView u.mem) b.output)
  | output (exactValue : reference b.scratch.bytes q =
      (site.status (statusWord u),some (toLE 32 (readLimbs u.mem b.challenge).value)))

inductive BodyPath (r : Runtime base b q fixed adx auth) (image : Crypto.Kzg.CellChallenge.X86_64.Image)
    (tick : Nat) (x : Point) : Record → Point → Prop
  | stop {f z} (validation : Route r tick x f z) : BodyPath r image tick x f z
  | run {f g y z} (validation : Route r tick x f y)
      (hashing : Success r image (tick + f.length) y g z) :
      BodyPath r image tick x (f ++ g) z

noncomputable def bodyBudget (r : Runtime base b q fixed adx auth) (image : Crypto.Kzg.CellChallenge.X86_64.Image) :=
  validationBudget q adx + successBudget image base r.top b q

structure Body (r : Runtime base b q fixed adx auth) (image : Crypto.Kzg.CellChallenge.X86_64.Image)
    (tick : Nat) (x : Point) (f : Record) (z : Point) (site : ReturnSite) : Prop where
  path : BodyPath r image tick x f z
  active : Active r z
  saved : Same (byteView x.cpu.mem) (byteView z.cpu.mem) (spill r.start)
  platform : Anchor image x.cpu z.cpu
  atEnd : Located base (.leave site) z.cpu
  response : Response b q x.cpu z.cpu site
  bound : f.length ≤ bodyBudget r image

namespace Body
variable {site : ReturnSite}

theorem safe (h : Body r image tick x f z site) : Allowed (ownership b (stack r.start) fixed) f := by
  cases h.path with
  | stop path => exact path.safe
  | run path run =>
    intro e hit
    exact (List.mem_append.mp hit).elim (path.safe e) (run.safe e)

theorem reject (path : Leg r tick x f z) (bound : f.length ≤ validationBudget q adx)
    (pos : Located base (.leave site) z.cpu)
    (result : reference b.scratch.bytes q = (site.status (statusWord z.cpu),none)) :
    Body r image tick x f z site :=
  ⟨.stop path.path,path.active,path.held.spills,Anchor.of_fixed image path.held.platform,
    pos,.failure result path.held.output,bound.trans (Nat.le_add_right _ _)⟩

theorem accept (path : Leg r tick x f y) (bound : f.length ≤ validationBudget q adx)
    (done : Success r image (tick + f.length) y g z) :
    Body r image tick x (f ++ g) z .success := by
  refine ⟨.run path.path done,done.active,path.held.spills.trans done.saved,
    (Anchor.of_fixed image path.held.platform).trans done.platform,done.site,.output ?_,?_⟩
  · have h := done.value
    rw [done.status] at h
    exact h
  · rw [List.length_append];exact Nat.add_le_add bound done.bound

theorem pair (level : r.top = d.top) (lm : ChildImages r image) (rm : ChildImages d image)
    (mapped : b.scratch.bytes ≤ 2^62)
    (ta tb : Nat) (a : Iteration.AtTest r .commit 0 x) (c : Iteration.AtTest d .commit 0 y)
    (df : x.cpu.flags.df = false) (dg : y.cpu.flags.df = false)
    : ∃ f z t site, Body r image ta x f z site ∧ Body d image tb y f t site := by
  obtain ⟨f,u,v,ran,res⟩ := ValidationRun.pair level lm.indices rm.indices ta tb a c
  rcases res with ⟨site,pos,loc,l,r'⟩|⟨good,ready,ca,cb⟩
  · exact ⟨f,u,v,site,reject ran.left ran.bound pos l,reject ran.right ran.bound loc r'⟩
  have fit := ready.1.ready
  obtain ⟨entries,tr⟩ := good.transcript fit (transcript_fits q _ fit.capacity mapped)
  have de := ran.left.held.platform
  have di := ran.right.held.platform
  simp only [platformState,Prod.mk.injEq] at de di
  obtain ⟨g,z,t,p,q'⟩ := Success.pair level lm.hash rm.hash lm.encoder rm.encoder
    (ta + f.length) (tb + f.length) ran.left.active ran.right.active tr ready
    (de.2.2.2.2.2.trans df) (di.2.2.2.2.2.trans dg) ca cb
  exact ⟨_,z,t,.success,accept ran.left ran.bound p,accept ran.right ran.bound q'⟩

#print axioms safe
#print axioms pair
end Body
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
