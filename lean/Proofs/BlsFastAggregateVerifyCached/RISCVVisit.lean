import Proofs.BlsFastAggregateVerifyCached.RISCVResolve
import Proofs.BlsFastAggregateVerifyCached.RISCVCombine

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree ScalarBoard)
open Crypto.BlsClearCofactor.RISCV64 (Live Ambient Included Trace)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsCoreVerify.RISCV64.Stages (Allowed Log Realized Scheduled ValidationImage)
open Crypto.BlsG1Double (onCurve)
variable {sc : BorrowScope} {ctx : Ambient sc}

variable {p u : Snapshot} (h : LoopSite l msg dst base sc a) (r : LoopSite l msg dst base sc b)
  (left right : Ambient sc) (same : a.reg 2#5 = b.reg 2#5)

def roundBound := BlsKeyValidatePoint.RISCV64.instructionBound + BlsG1AddAffine.RISCV64.traceBound + 292

theorem Following.at_index (live : p.live sc) (f : Following l msg base a keys n tail point c p.cpu) :
    (walk l msg base ctx a keys).atIndex n point c tail p := by
  cases tail with
  | nil => exact ⟨live,f⟩
  | cons => exact ⟨live,f⟩

include h r same left right in
theorem LoopSite.iteration (keys : KeyTable) :
    Walk.PairedRound (walk l msg base left a keys) (walk l msg base right b keys) keys l.table.count roundBound := by
  intro n i tail point c d s t curve valid good hits ready ready'
  obtain ⟨live,g⟩ := ready
  obtain ⟨live',other⟩ := ready'
  by_cases ok : i < l.table.count
  · obtain ⟨e,u,f,len,run,run',lhs,rhs⟩ := g.resolve h r left right same live live' other ok valid good hits
    cases result : G1.keyValidatePoint (keys i) with
    | error err =>
      have reject : keyRejected keys i = true := by rw [keyRejected,result]
      refine ⟨e,u,f,run,run',by unfold roundBound;omega,?_,?_⟩
      · rw [Walk.after,if_pos ok,result];exact ⟨run.live,lhs.reject reject⟩
      · rw [Walk.after,if_pos ok,result];exact ⟨run'.live,rhs.reject reject⟩
    | ok q =>
      obtain ⟨k,x,y,count,px,py,fx,fy⟩ := lhs.combine h r left right same run.live run'.live valid good
        curve result ⟨Table.member_of_drop g.progress,ok⟩ g.progress g.length rhs
      refine ⟨e ++ k,x,y,run.append px,run'.append py,?_,?_,?_⟩
      · rw [List.length_append,roundBound];omega
      · rw [Walk.after,if_pos ok,result];exact fx.at_index px.live
      · rw [Walk.after,if_pos ok,result];exact fy.at_index py.live
  · obtain ⟨e,len,m,w⟩ := g.guard_pair h.toWalkAccess r.toWalkAccess other
    obtain ⟨x,px,hx⟩ := h.realize left live g.data.effect m
    obtain ⟨y,py,hy⟩ := r.realize right live' other.data.effect w
    refine ⟨e,x,y,px,py,by unfold roundBound;omega,?_,?_⟩
    · rw [Walk.after,if_neg ok]
      exact ⟨px.live,by rw [hx];exact g.reject h.entry.inputs.valid.table ok⟩
    · rw [Walk.after,if_neg ok]
      exact ⟨py.live,by rw [hy];exact other.reject r.entry.inputs.valid.table ok⟩

def loopBound (l : Layout) := 138 + l.table.indices.length * roundBound

def initialSnapshot (m : Machine) (a : CPU) : Snapshot := ⟨0,m,a,a⟩

include h left in
theorem LoopSite.prefix {m : Machine} {e : Trace}
    (live : (initialSnapshot m a).live sc) (run : Replay base a e (seeded a))
    (fit : l.fits) (more : l.table.indices ≠ []) (table : l.table.Encoding keys c (memory a)) :
    ∃ x, Segment left (initialSnapshot m a) e x ∧
      (walk l msg base left a keys).atIndex 0 G1.zero c l.table.indices x := by
  have frame : Frame (stack a) (memory a) (memory a) := ⟨.refl _,fun _ _ => rfl⟩
  obtain ⟨x,path,hx⟩ := h.realize left live (frame.effect l) run
  have initial := h.toLaunch.top fit more table
  rw [← hx] at initial
  refine ⟨x,path,?_⟩
  generalize he : l.table.indices = idx at initial more ⊢
  cases idx with
  | nil => exact False.elim (more rfl)
  | cons => exact ⟨path.live,initial⟩

include h r same left right in
theorem LoopSite.visit_pair {ma mb : Machine} (fit : l.fits) (more : l.table.indices ≠ [])
    (la : (initialSnapshot ma a).live sc) (lb : (initialSnapshot mb b).live sc)
    (table : l.table.Encoding keys c (memory a)) (rightTable : l.table.Encoding keys d (memory b))
    (valid : ValidCache l.table.count c) (good : ValidCache l.table.count d)
    (hits : SameHits keys l.table.count l.table.indices c d) :
    ∃ e x y, Segment left (initialSnapshot ma a) e x ∧ Segment right (initialSnapshot mb b) e y ∧
      List.length e ≤ loopBound l ∧
      Finished l msg base a keys (aggregate keys l.table.count G1.zero 0 l.table.indices)
        (visit keys l.table.count l.table.indices c) x.cpu ∧
      Finished l msg base b keys (aggregate keys l.table.count G1.zero 0 l.table.indices)
        (visit keys l.table.count l.table.indices d) y.cpu := by
  obtain ⟨e,len,m,w⟩ := h.toLaunch.paired r.toLaunch same fit more
  obtain ⟨a',pa,initial⟩ := h.prefix left la m fit more table
  obtain ⟨b',pb,initial'⟩ := r.prefix right lb w fit more rightTable
  obtain ⟨k,x,y,p,q,nk,z,z'⟩ := Walk.paired_loop _ _ (h.iteration r left right same keys)
    l.table.indices 0 G1.zero (.inl rfl) valid good hits initial initial'
  exact ⟨e ++ k,x,y,pa.append p,pb.append q,
    by rw [loopBound,List.length_append,len];exact Nat.add_le_add_left nk _,z.2,z'.2⟩

#print axioms Following.at_index
#print axioms LoopSite.iteration
#print axioms LoopSite.prefix
#print axioms LoopSite.visit_pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
