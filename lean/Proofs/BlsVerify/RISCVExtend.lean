import Proofs.BlsVerify.RISCVNested
import Proofs.BlsVerify.RISCVAmbient
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)


open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.BlsClearCofactor.RISCV64 (Live Ambient Included Trace)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsKeyValidatePoint.RISCV64 (scopeAt fullStack callerInput callerOutput)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
open Crypto.BlsHashToG2Point (savedAt)
variable {sc : BorrowScope} {ctx : Ambient sc} {i : Nat} {m n : Machine} {x y u v : CPU}
  {e : Trace} {log : Log} {top : Addr} {c : Context} {g : Grant l.hash c top}

open Crypto.RISCV64.SailPort (ScalarBoard)


variable {origin origin' : CPU} {other : Ambient sc} {m' n' : Machine}

theorem Setup.extend_start (p : Setup l msg dst base sc g a) (inc : Included c.sc sc)
    (board : ScalarBoard m) (state : StateAgrees m origin) (ready : AccessReady base sc a)
    (sites : Platform l msg base top sc a) (ctx : Ambient sc)
    (front : Realized ctx origin log a) {z : Log} (path : Journey base sc g msg dst a z s) :
    ∃ n x, NestedExecution base ctx m origin a (log ++ z) n s x := by
  obtain ⟨step,keep⟩ := path.realize (ctx := ctx) inc sites.images p.ram ready
  obtain ⟨n,x,run,live,sys,rights⟩ := (front.append step).run 0 ⟨board,state,.refl _ _⟩
  exact ⟨n,x,run,live,sys,rights,path.fixed,keep⟩

theorem Setup.extend_pair (p : Setup l msg dst base sc g a) (q : Setup l msg dst base sc g b)
    (pub : Same l a b) (inc : Included c.sc sc)
    (left : Platform l msg base top sc a) (right : Platform l msg base top sc b)
    (initial : AccessReady base sc a) (initial' : AccessReady base sc b)
    (ctx other : Ambient sc) (board : ScalarBoard m) (board' : ScalarBoard m')
    (state : StateAgrees m origin) (state' : StateAgrees m' origin')
    (front : Realized ctx origin log a) (back : Realized other origin' log b) :
    ∃ k s₁ t₁ u v z w, List.length k ≤ log.length + instructionBound g ∧
      NestedExecution base ctx m origin a k u s₁ z ∧ NestedExecution base other m' origin' b k v t₁ w ∧
      Outcome l a s₁ ∧ Outcome l b t₁ := by
  obtain ⟨e,sa,sb,count,h,j,stop⟩ := p.before_key q pub
  obtain ⟨ma,xa,first⟩ := p.extend_start inc board state initial left ctx front h
  obtain ⟨mb,xb,second⟩ := q.extend_start inc board' state' initial' right other back j
  obtain ⟨k,s,t,u,v,z,w,limit,i,r,ox,oy⟩ := p.nested_middle q pub inc left right first second stop
  obtain ⟨f,bound,pa,pb,aa,bb⟩ := close_pair p.entry q.entry ox oy i.fixed r.fixed pub.sp
  have path : Journey base sc g msg dst s (nativeEvents f) (returned s) :=
    .wrapper (p.entry.image _ (ox.1.effect p.entry)) pa
  have path' : Journey base sc g msg dst t (nativeEvents f) (returned t) :=
    .wrapper (q.entry.image _ (oy.1.effect q.entry)) pb
  obtain ⟨lastA,cpuA,execA⟩ := i.follow p inc left path
  obtain ⟨lastB,cpuB,execB⟩ := r.follow q inc right path'
  refine ⟨_,_,_,lastA,lastB,cpuA,cpuB,?_,execA,execB,aa,bb⟩
  rw [List.length_append,nativeEvents,List.length_map,bound]
  rw [List.length_append] at limit
  unfold instructionBound
  omega

#print axioms Setup.extend_start
#print axioms Setup.extend_pair

end Crypto.BlsCoreVerify.RISCV64.Stages
