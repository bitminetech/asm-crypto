import Proofs.BlsEthFastAggregateVerify.RISCVAmbient
import Proofs.BlsEthFastAggregateVerify.Protection

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage linked_stable)

variable {s t u a b entry : CPU} {sc small : BorrowScope} {base top : Addr}
  {e f : Trace} {tick : Nat} {m n : Machine} {ctx : Ambient sc}

open Crypto.BlsHashToG2Point (Input savedAt)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
open Crypto.BlsHashToG2Point.RISCV64.Stages (Grants CofactorSpace)
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.BlsG2Uncompress.RISCV64 (scope)
open Crypto.BlsG2InSubgroup.RISCV64 (scopeAt)
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Region)


open Crypto.BlsCoreVerify (wire)
open BlsCoreVerify.RISCV64.Stages (Allowed Log Realized Scheduled)
open BlsFastVerify.RISCV64.Stages (Segment)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsClearCofactor.RISCV64 (Live)

variable {l : Layout} {msg : Input l.child.hash l.msg} {dst : Input l.child.hash DST}
  {c : Context} {g : l.verifies → Grant l.child.hash c top} {other : Ambient sc}
  {m' n' : Machine} {log : Log} {x y : CPU}

structure Same (l : Layout) (a b : CPU) : Prop where
  sp : a.reg 2#5 = b.reg 2#5
  key : l.keys.keys (memory a) = l.keys.keys (memory b)
  sig : wire (l.child.core (stack a)) (memory a) = wire (l.child.core (stack b)) (memory b)

structure Setup (l : Layout) (msg : Input l.child.hash l.msg) (dst : Input l.child.hash DST)
    (base : Addr) (sc : BorrowScope) (g : l.verifies → Grant l.child.hash c top) (a : CPU) : Prop where
  entry : Entry l msg dst base a
  worker : ∀ fit, BlsFastVerify.RISCV64.Stages.SiteForEthereum l.child msg dst (coreBase base) sc (g fit) (launch base a)
  loaded : l.verifies → BlsFastVerify.RISCV64.Stages.AccessReady (coreBase base) sc (launch base a)

abbrev Platform (l : Layout) (msg : Input l.child.hash l.msg) (base top : Addr) (sc : BorrowScope)
    (a : CPU) := l.verifies → BlsFastVerify.RISCV64.Stages.Platform l.child msg (coreBase base) top sc (launch base a)

structure Execution (base : Addr) (ctx : Ambient sc) (m : Machine) (a : CPU)
    (log : Log) (n : Machine) (s x : CPU) : Prop where
  run : Scheduled ctx 0 m a log n x
  live : Live sc n s x
  system : SystemRegistersAgree m n
  rights : Allowed sc log

theorem Entry.finish (p : Entry l msg dst base a) (init : AccessReady base sc a)
    (h : Segment ctx 0 m a log n s x)
    (r : Ready l base .worker a s)
    (back : Replay base s e (done .worker s)) :
    ∃ last y, Execution base ctx m a (log ++ nativeEvents e) last (done .worker s) y := by
  have keep := r.answer.effect
  have ready : AccessReady base sc s := init.keep keep.access.perms
  obtain ⟨last,y,run,live,sys,access⟩ :=
    (ready.realize (ctx := ctx) (p.image s keep) back).run log.length h.live
  exact ⟨last,y,h.run.append (by rw [Nat.zero_add]; exact run),live,h.system.trans sys,
    fun row hit => (List.mem_append.mp hit).elim (h.rights row) (access row)⟩

theorem Entry.short_run (p : Entry l msg dst base a) (init : AccessReady base sc a)
    (board : ScalarBoard m) (state : StateAgrees m a) (path : Replay base a e s) :
    ∃ n x, Execution base ctx m a (nativeEvents e) n s x := by
  obtain ⟨n,x,run,live,sys,access⟩ :=
    (init.realize (ctx := ctx) (p.image _ (.refl ..)) path).run 0 ⟨board,state,.refl _ _⟩
  exact ⟨n,x,run,live,sys,access⟩

open Classical in
noncomputable def instructionBound (g : l.verifies → Grant l.child.hash c top) (a : CPU) :=
  if fit : l.verifies then BlsFastVerify.RISCV64.Stages.instructionBound (base := coreBase base) (g fit) (launch base a) + 39
  else if l.fits then 69 else 35

theorem Setup.complete (p : Setup l msg dst base sc g a) (q : Setup l msg dst base sc g b)
    (pub : Same l a b) (inc : Included c.sc sc)
    (left : Platform l msg base top sc a) (right : Platform l msg base top sc b)
    (initial : AccessReady base sc a) (initial' : AccessReady base sc b)
    (held : ∀ p, l.keys.region.Contains p → sc.shared p)
    (ctx other : Ambient sc) (board : ScalarBoard m) (board' : ScalarBoard m')
    (state : StateAgrees m a) (state' : StateAgrees m' b) :
    ∃ k s₁ t₁ u v z w, List.length k ≤ instructionBound (base := base) g a ∧
      Execution base ctx m a k u s₁ z ∧ Execution base other m' b k v t₁ w ∧
      Outcome l a s₁ ∧ Outcome l b t₁ := by
  by_cases fit : l.verifies
  · obtain ⟨e,n,r,t⟩ := p.entry.prefix q.entry fit pub.sp
    have first := p.entry.worker_setup fit (p.worker fit)
    have second := q.entry.worker_setup fit (q.worker fit)
    have same := p.entry.worker_same q.entry fit pub.sp pub.key pub.sig
    obtain ⟨k,s,u,ma,mb,x,y,limit,i,j,ox,oy⟩ := first.prefixed second same inc
      (left fit) (right fit) (p.loaded fit) (q.loaded fit) held ctx other board board' state state'
      (initial.realize (p.entry.image _ (.refl ..)) r)
      (initial'.realize (q.entry.image _ (.refl ..)) t)
    have ra := p.entry.accept fit ox
    have rb := q.entry.accept fit oy
    obtain ⟨f,len,pa,pb,aa,bb⟩ := close_pair p.entry q.entry ra rb pub.sp
    obtain ⟨lastA,cpuA,execA⟩ := p.entry.finish initial i ra pa
    obtain ⟨lastB,cpuB,execB⟩ := q.entry.finish initial' j rb pb
    refine ⟨_,_,_,lastA,lastB,cpuA,cpuB,?_,execA,execB,aa,bb⟩
    rw [instructionBound,dif_pos fit,List.length_append,nativeEvents,List.length_map,len]
    rw [nativeEvents,List.length_map,n] at limit
    omega
  · by_cases room : l.fits
    · have zero : l.keys.count = 0 := Classical.byContradiction (fun nz => fit ⟨room,nz⟩)
      obtain ⟨e,n,r,t⟩ := p.entry.empty_pair q.entry room zero pub.sp
      obtain ⟨f,len,ra,rb,aa,bb⟩ := close_pair p.entry q.entry
        (p.entry.empty_ready room zero) (q.entry.empty_ready room zero) pub.sp
      obtain ⟨ma,xa,i⟩ := p.entry.short_run (ctx := ctx) initial board state (r.append ra)
      obtain ⟨mb,xb,j⟩ := q.entry.short_run (ctx := other) initial' board' state' (t.append rb)
      refine ⟨_,_,_,ma,mb,xa,xb,?_,i,j,aa,bb⟩
      rw [instructionBound,dif_neg fit,if_pos room,nativeEvents,List.length_map,List.length_append,n,len]
    · obtain ⟨e,n,r,t⟩ := p.entry.begin_pair q.entry pub.sp
      obtain ⟨f,len,ra,rb,aa,bb⟩ := close_pair p.entry q.entry
        (p.entry.reject room) (q.entry.reject room) pub.sp
      obtain ⟨ma,xa,i⟩ := p.entry.short_run (ctx := ctx) initial board state (r.append ra)
      obtain ⟨mb,xb,j⟩ := q.entry.short_run (ctx := other) initial' board' state' (t.append rb)
      refine ⟨_,_,_,ma,mb,xa,xb,?_,i,j,aa,bb⟩
      rw [instructionBound,dif_neg fit,if_neg room,nativeEvents,List.length_map,List.length_append,n,len]

#print axioms Entry.finish
#print axioms Entry.short_run
#print axioms Setup.complete

end Crypto.BlsEthFastAggregateVerify.RISCV64.Stages
