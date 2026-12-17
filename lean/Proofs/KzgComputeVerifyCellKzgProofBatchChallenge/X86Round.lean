import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ItemCall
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

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

namespace Iteration
variable {i : Fin (j.size q)} {x y z t : Point} {f : Record}

def record (es : Trace) : Record := es

theorem record_length (es : Trace) : (record es).length = es.length := by
  simp [record]

def cost (adx : Bool) := limit adx + 21

def publicBefore (base sp : Address) (b : Buffers) (q : Request) (j : Iteration) (k : Nat) : Record :=
  record (j.beforeTrace base sp b q k) ++ record (j.site.call.events base sp)

theorem publicBefore_bound (base sp : Address) (b : Buffers) (q : Request) (j : Iteration) (k : Nat) :
    (j.publicBefore base sp b q k).length ≤ 17 := by
  rw [publicBefore,List.length_append,record_length,record_length]
  exact Nat.add_le_add (before_bound _ _ _ _ _ _) (by change 1 ≤ 1;decide)

inductive Travel (r : Runtime base b q fixed adx auth) : Nat → Point → Record → Point → Prop
  | wrap {tick x es y} (path : Segment r tick x es y) : Travel r tick x (record es) y
  | child {tick x j i f y} (path : Run r tick x j i f y) : Travel r tick x f y
  | join {tick x f y g z} (one : Travel r tick x f y)
      (two : Travel r (tick + f.length) y g z) : Travel r tick x (f ++ g) z

theorem Travel.safe (h : Travel r tick x f y) :
    Allowed (ownership b (stack r.start) fixed) f := by
  induction h with
  | wrap path => exact path.2
  | child path =>
    obtain ⟨_,run⟩ := path
    exact run.bounds.2
  | join _ _ left right =>
    intro e hit
    rcases List.mem_append.mp hit with a|a
    · exact left e a
    · exact right e a

theorem Sent.travel (a : Sent r j i tick x y v) :
    Travel r tick x (j.publicBefore base r.top b q i.val) y := by
  obtain ⟨z,p,c⟩ := a.prep
  refine .join (.wrap p) ?_
  rw [record_length]
  exact .wrap c

def loopTrace (base sp : Address) (b : Buffers) (q : Request) (j : Iteration) (k : Nat)
    (f : Record) (word : Address) :=
  (j.publicBefore base sp b q k ++ f) ++ record (j.afterTrace base sp word)

theorem loop_bound {f : Record} (bound : f.length ≤ limit adx)
    (base sp : Address) (b : Buffers) (q : Request) (j : Iteration) (k : Nat) (word : Address) :
    (j.loopTrace base sp b q k f word).length ≤ cost adx := by
  rw [loopTrace,List.length_append,List.length_append,record_length]
  have := publicBefore_bound base sp b q j k
  have := after_bound j base sp word
  unfold cost
  omega

theorem Sent.complete (a : Sent r j i tick x y v)
    (actual : Run r (tick + (j.publicBefore base r.top b q i.val).length) y j i f z) :
    ∃ t, Travel r tick x (j.loopTrace base r.top b q i.val f (statusWord z.cpu)) t ∧
      Active r t ∧ HeldFrame r.start b x.cpu t.cpu ∧ Step base b q j i t.cpu ∧ Response base b q j i v z.cpu ∧
      f.length ≤ limit adx := by
  obtain ⟨active,response,cost,_⟩ := a.arrive actual
  obtain ⟨t,leg,out,held,done⟩ := response.finish active a.pending
    (tick + (j.publicBefore base r.top b q i.val ++ f).length)
  have frame : HeldFrame r.start b x.cpu t.cpu := by
    obtain ⟨_,run⟩ := actual
    exact (a.held.trans (run.held r.entry a.launch)).trans held
  exact ⟨t,.join (.join a.travel (.child actual)) (.wrap leg),out,frame,done,response,cost⟩

theorem round_pair (level : r.top = d.top) (i : Fin (j.size q)) (ta tb : Nat)
    (a : AtTest r j i.val x) (other : AtTest d j i.val y) :
    ∃ p o trace, Travel r ta x trace p ∧ Travel d tb y trace o ∧ Active r p ∧ Active d o ∧
      HeldFrame r.start b x.cpu p.cpu ∧ HeldFrame d.start b y.cpu o.cpu ∧
      Step base b q j i p.cpu ∧ Step base b q j i o.cpu ∧ trace.length ≤ cost adx := by
  obtain ⟨u,v,left⟩ := a.send (i := i) ta
  obtain ⟨w,h,right⟩ := other.send (i := i) tb
  obtain ⟨f,g,l,first,second⟩ := left.pair right level
    (ta + (j.publicBefore base r.top b q i.val).length)
    (tb + (j.publicBefore base d.top b q i.val).length)
  obtain ⟨p,moved,live,heldX,state,rx,bound⟩ := left.complete first
  obtain ⟨o,next,ok,heldY,done,ry,_⟩ := right.complete second
  have share : j.loopTrace base r.top b q i.val f (statusWord g.cpu) =
      j.loopTrace base d.top b q i.val f (statusWord l.cpu) := by
    rw [level,loopTrace,loopTrace,j.after_shared base d.top _ _ (rx.same ry)]
  rw [← share] at next
  exact ⟨p,o,_,moved,next,live,ok,heldX,heldY,state,done,loop_bound bound _ _ _ _ _ _ _⟩

#print axioms Travel.safe
#print axioms round_pair
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
