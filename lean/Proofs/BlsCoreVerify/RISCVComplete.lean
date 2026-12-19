import Proofs.BlsCoreVerify.RISCVExecution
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

noncomputable def middleLimit (g : Grant l.hash c top) :=
  BlsKeyValidatePoint.RISCV64.instructionBound + (2 + successLimit g)

noncomputable def instructionBound (g : Grant l.hash c top) :=
  beforeLimit + middleLimit g + 15

variable {other : Ambient sc} {m' n' : Machine}

theorem Setup.middle (p : Setup l msg dst base sc g a) (q : Setup l msg dst base sc g b)
    (pub : Same l a b) (inc : Included c.sc sc)
    (left : Platform l msg base top sc a) (right : Platform l msg base top sc b)
    (first : Execution base ctx m a log n s x)
    (second : Execution base other m' b log n' t y)
    (atKey : BeforeValidation l msg base a b s t) :
    ∃ k s₁ t₁ u v z w, List.length k ≤ log.length + middleLimit g ∧
      Execution base ctx m a k u s₁ z ∧ Execution base other m' b k v t₁ w ∧
      AtExit l msg base a s₁ ∧ AtExit l msg base b t₁ := by
  rcases atKey with ⟨sa,sb⟩ | ⟨sa,sb⟩
  · exact ⟨log,s,t,n,n',x,y,Nat.le_add_right _ _,first,second,sa,sb⟩
  · have img := left.validation sa first.live.agree
    have img' := right.validation sb second.live.agree
    have res := sa.resources p.entry left.aligned ctx first.live.agree img
    have res' := sb.resources q.entry right.aligned other second.live.agree img'
    have same := paired_key_public p.entry q.entry pub sa sb first.live.agree second.live.agree img img'
    obtain ⟨events,ma,mb,xa,xb,count,run,run',r,r'⟩ :=
      BlsKeyValidatePoint.RISCV64.retire_pair
        (envS := (nested ctx img.included log.length).schedule)
        (envT := (nested other img'.included log.length).schedule)
        (sa.inputs first.live.agree).1 (sb.inputs second.live.agree).1
        res res' same first.live.board second.live.board first.live.state second.live.state
    obtain ⟨u,h,j⟩ := first.key_step p.entry sa img run r
    obtain ⟨v,k,z⟩ := second.key_step q.entry sb img' run' r'
    obtain ⟨tail,out,out',bound,pa,pb,doneA,doneB⟩ := p.route_key q pub j z
    obtain ⟨lastA,cpuA,execA⟩ := h.follow p inc left pa
    obtain ⟨lastB,cpuB,execB⟩ := k.follow q inc right pb
    refine ⟨_,out,out',lastA,lastB,cpuA,cpuB,?_,execA,execB,doneA,doneB⟩
    simp only [List.length_append,nativeEvents,List.length_map,Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add count bound) _

theorem Setup.complete (p : Setup l msg dst base sc g a) (q : Setup l msg dst base sc g b)
    (pub : Same l a b) (inc : Included c.sc sc)
    (left : Platform l msg base top sc a) (right : Platform l msg base top sc b)
    (initial : AccessReady base sc a) (initial' : AccessReady base sc b)
    (ctx other : Ambient sc) (board : ScalarBoard m) (board' : ScalarBoard m')
    (state : StateAgrees m a) (state' : StateAgrees m' b) :
    ∃ k s₁ t₁ u v z w, List.length k ≤ instructionBound g ∧
      Execution base ctx m a k u s₁ z ∧ Execution base other m' b k v t₁ w ∧
      Outcome l a s₁ ∧ Outcome l b t₁ := by
  obtain ⟨e,sa,sb,count,h,j,stop⟩ := p.before_key q pub
  obtain ⟨ma,xa,first⟩ := p.start_path inc board state initial left ctx h
  obtain ⟨mb,xb,second⟩ := q.start_path inc board' state' initial' right other j
  obtain ⟨k,s,t,u,v,z,w,limit,i,r,ox,oy⟩ := p.middle q pub inc left right first second stop
  obtain ⟨f,bound,pa,pb,aa,bb⟩ := close_pair p.entry q.entry ox oy i.fixed r.fixed pub.sp
  have path : Journey base sc g msg dst s (nativeEvents f) (returned s) :=
    .wrapper (p.entry.image _ (ox.1.effect p.entry)) pa
  have path' : Journey base sc g msg dst t (nativeEvents f) (returned t) :=
    .wrapper (q.entry.image _ (oy.1.effect q.entry)) pb
  obtain ⟨lastA,cpuA,execA⟩ := i.follow p inc left path
  obtain ⟨lastB,cpuB,execB⟩ := r.follow q inc right path'
  refine ⟨_,_,_,lastA,lastB,cpuA,cpuB,?_,execA,execB,aa,bb⟩
  rw [List.length_append,nativeEvents,List.length_map,bound]
  exact Nat.add_le_add_right (limit.trans (Nat.add_le_add_right count _)) _

#print axioms Setup.middle
#print axioms Setup.complete

end Crypto.BlsCoreVerify.RISCV64.Stages
