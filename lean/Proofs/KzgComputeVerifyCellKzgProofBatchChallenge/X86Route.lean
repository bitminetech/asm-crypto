import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexFlow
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

inductive Route (r : Runtime base b q fixed adx auth) : Nat → Point → Record → Point → Prop
  | items {tick x f y} (path : Iteration.Travel r tick x f y) : Route r tick x f y
  | indices {tick x es y} (path : IndexRun r tick x es y) : Route r tick x (record es) y
  | join {tick x f y g z} (first : Route r tick x f y)
      (last : Route r (tick + f.length) y g z) : Route r tick x (f ++ g) z

theorem Route.safe (h : Route r tick x f y) :
    Allowed (ownership b (stack r.start) fixed) f := by
  induction h with
  | items path => exact path.safe
  | indices path => exact path.actual.allowed
  | join _ _ left right =>
    intro e hit
    rcases List.mem_append.mp hit with a|a
    · exact left e a
    · exact right e a

structure Leg (r : Runtime base b q fixed adx auth) (tick : Nat) (x : Point)
    (f : Record) (y : Point) : Prop where
  path : Route r tick x f y
  held : HeldFrame r.start b x.cpu y.cpu
  active : Active r y

theorem Leg.wrap (path : Segment r tick x es y) (active : Active r y)
    (frame : HeldFrame r.start b x.cpu y.cpu) : Leg r tick x (record es) y :=
  ⟨.items (.wrap path),frame,active⟩

theorem Leg.join (a : Leg r tick x f y) (c : Leg r (tick + f.length) y g z) :
    Leg r tick x (f ++ g) z :=
  ⟨a.path.join c.path,a.held.trans c.held,c.active⟩

structure Both (r d : Runtime base b q fixed adx auth) (ta tb : Nat) (x y : Point)
    (n : Nat) (f : Record) (z t : Point) : Prop where
  left : Leg r ta x f z
  right : Leg d tb y f t
  bound : f.length ≤ n

theorem Both.join {p o : Point} (a : Both r d ta tb x y n f z t)
    (c : Both r d (ta + f.length) (tb + f.length) z t m g p o) :
    Both r d ta tb x y (n+m) (f ++ g) p o :=
  ⟨a.left.join c.left,a.right.join c.right,by rw [List.length_append];exact Nat.add_le_add a.bound c.bound⟩

theorem Both.weaken (a : Both r d ta tb x y n f z t) (h : n ≤ m) :
    Both r d ta tb x y m f z t :=
  ⟨a.left,a.right,a.bound.trans h⟩

theorem Restart.both (step : Restart) (level : r.top = d.top) (ta tb : Nat)
    (a : Active r x) (c : Active d y)
    (work : Working x.cpu b q q.m) (data : Working y.cpu b q q.m)
    (left : Located base step.block x.cpu) (right : Located base step.block y.cpu) :
    ∃ f z t, Both r d ta tb x y 1 f z t ∧ AtHead z.cpu b q step.phase 0 ∧
      Located base (testBlock step.phase) z.cpu ∧ AtHead t.cpu b q step.phase 0 ∧
      Located base (testBlock step.phase) t.cpu := by
  obtain ⟨z,path,ok,frame,head,pc⟩ := step.execute_reset a ta work left
  obtain ⟨t,run,act,held,start,loc⟩ := step.execute_reset c tb data right
  rw [← level] at run
  refine ⟨_,z,t,⟨Leg.wrap path ok frame,Leg.wrap run act held,?_⟩,head,pc,start,loc⟩
  rw [Iteration.record_length,step.length]

theorem StatusSite.after_call (site : StatusSite) (a : Active r x) (data : Working x.cpu b q q.m)
    (link : x.cpu.rip = site.call.link base) (tick : Nat) :
    ∃ y, Leg r tick x (record (site.events base r.top (statusWord x.cpu))) y ∧
      Working y.cpu b q q.m ∧ Located base (site.dest (statusWord x.cpu)) y.cpu ∧
      statusWord y.cpu = statusWord x.cpu := by
  have path := site.checked a.context link data.live r.image.branches
  obtain ⟨_,dest,same,word,_,keep⟩ := site.step link data.live r.image.branches
  obtain ⟨y,seg,active,c⟩ := a.execute tick path same.stack same.live
  rw [a.level] at seg
  exact ⟨y,Leg.wrap seg active ((same.held r.start b path.path.keeps_platform).trans (c.held r.entry)),
    (c.working (keep data) (a.related same.stack)).1,c.pc.trans dest,c.word.trans word⟩

#print axioms Route.safe
#print axioms Restart.both
#print axioms StatusSite.after_call
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
