import Proofs.BlsCoreVerify.RISCVComplete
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

/-- Carry the original caller's schedule and clock through the nested validation call. -/
structure NestedExecution (base : Addr) (ctx : Ambient sc) (m : Machine) (origin a : CPU)
    (log : Log) (n : Machine) (s x : CPU) : Prop where
  run : Scheduled ctx 0 m origin log n x
  live : Live sc n s x
  system : SystemRegistersAgree m n
  rights : Allowed sc log
  fixed : BlsXmd.RISCV64.Plain a s
  ready : AccessReady base sc s

theorem NestedExecution.advance {extra : Log} {last : Machine}
    (h : NestedExecution base ctx m origin a log n s x)
    (run : Scheduled ctx log.length n x extra last y) (live : Live sc last t y)
    (sys : SystemRegistersAgree n last) (access : Allowed sc extra)
    (fixed : BlsXmd.RISCV64.Plain s t) (ready : AccessReady base sc t) :
    NestedExecution base ctx m origin a (log ++ extra) last t y :=
  ⟨h.run.append (by rw [Nat.zero_add];exact run),live,h.system.trans sys,
    fun row hr => (List.mem_append.mp hr).elim (h.rights row) (access row),h.fixed.trans fixed,ready⟩

theorem NestedExecution.follow {extra : Log} (h : NestedExecution base ctx m origin a log n s x)
    (p : Setup l msg dst base sc g a) (inc : Included c.sc sc)
    (sites : Platform l msg base top sc a) (path : Journey base sc g msg dst s extra t) :
    ∃ last y, NestedExecution base ctx m origin a (log ++ extra) last t y := by
  obtain ⟨step,keep⟩ := path.realize (ctx := ctx) inc sites.images p.ram h.ready
  obtain ⟨last,y,run,live,sys,rights⟩ := step.run log.length h.live
  exact ⟨last,y,h.advance run live sys rights path.fixed keep⟩

theorem NestedExecution.key_step {last : Machine}
    (h : NestedExecution base ctx m origin a log n s x) (p : Entry l msg dst base a)
    (start : AtKey l msg base a s) (image : ValidationImage (keyBase base) sc x)
    (path : BlsKeyValidatePoint.RISCV64.Path (scopeAt (keyBase base) x)
      (nested ctx image.included log.length).schedule 0 n x e last y)
    (result : BlsKeyValidatePoint.RISCV64.Result (keyBase base) x y) :
    ∃ u, NestedExecution base ctx m origin a (log ++ nativeEvents e) last u y ∧ KeyDecision l msg base a u := by
  obtain ⟨decision,fixed,keep⟩ := start.verified p h.live image path result
  obtain ⟨run,live,access⟩ := key_resumed image.included h.live path
  exact ⟨_,h.advance run live path.system access fixed (keep h.ready),decision⟩

theorem Setup.nested_middle (p : Setup l msg dst base sc g a) (q : Setup l msg dst base sc g b)
    (pub : Same l a b) (inc : Included c.sc sc)
    (left : Platform l msg base top sc a) (right : Platform l msg base top sc b)
    (first : NestedExecution base ctx m origin a log n s x)
    (second : NestedExecution base other m' origin' b log n' t y)
    (atKey : BeforeValidation l msg base a b s t) :
    ∃ k s₁ t₁ u v z w, List.length k ≤ log.length + middleLimit g ∧
      NestedExecution base ctx m origin a k u s₁ z ∧ NestedExecution base other m' origin' b k v t₁ w ∧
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

#print axioms NestedExecution.advance
#print axioms NestedExecution.follow
#print axioms NestedExecution.key_step
#print axioms Setup.nested_middle

end Crypto.BlsCoreVerify.RISCV64.Stages
