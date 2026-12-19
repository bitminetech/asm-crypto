import Proofs.BlsFastVerify.RISCVExtend
import Proofs.BlsFastVerify.RISCVEncodePair

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.RISCV64 (CPU Addr)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch

open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live Trace)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_inside key_outside key_retained key_resumed
  Allowed Log Scheduled Realized)
open Crypto.BlsKeyValidatePoint.RISCV64 (native_agree_reg)

variable {sc : BorrowScope} {ctx other : Ambient sc} {tick : Nat} {m n m' n' : Machine}
  {x y z x' y' : CPU} {e : Trace} {log : Log}

open Crypto.BlsCoreVerify (wire)
open Crypto.BlsXmd.RISCV64 (Context Plain)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
variable {top : Addr} {c : Context} {g : Grant l.hash c top}

structure Same (l : Layout) (a b : CPU) : Prop where
  sp : a.reg 2#5 = b.reg 2#5
  keys : l.keys.keys (memory a) = l.keys.keys (memory b)
  sig : wire (l.core (stack a)) (memory a) = wire (l.core (stack b)) (memory b)

theorem Same.stack_eq (h : Same l a b) : stack a = stack b := by unfold stack;rw [h.sp]

structure Setup (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Addr) (sc : BorrowScope) (g : Grant l.hash c top) (a : CPU) : Prop where
  entry : Entry l msg dst base a
  sum : SumSite sc (launch base a)
  aligned : (base + 86#64) &&& ~~~(1#64) = base + 86#64
  encode : ∀ {s}, Landing l msg (stack a) base .compress s →
    Effect l (stack a) (memory a) (memory s) → EncodeSite base sc s
  worker : ∀ {s}, Landing l msg (stack a) base .core s → Effect l (stack a) (memory a) (memory s) →
    BlsCoreVerify.RISCV64.Stages.SiteForVerify (l.core (stack a)) msg dst (coreBase base) sc g s
  loaded : ∀ {s}, Landing l msg (stack a) base .core s → Effect l (stack a) (memory a) (memory s) →
    BlsCoreVerify.RISCV64.Stages.AccessReady (coreBase base) sc s

abbrev Platform (l : Layout) (msg : Input l.hash l.msg) (base top : Addr) (sc : BorrowScope) (a : CPU) :=
  ∀ {s}, Landing l msg (stack a) base .core s → Effect l (stack a) (memory a) (memory s) →
    BlsCoreVerify.RISCV64.Stages.Platform (l.core (stack a)) msg (coreBase base) top sc s

structure Visit (ctx : Ambient sc) (m : Machine) (a : CPU) (log : Log) (n : Machine) (s x : CPU) : Prop where
  path : Segment ctx 0 m a log n s x
  fixed : Plain a s

theorem dispatch_fixed (site : CallSite) (base : Addr) (s : CPU) :
    Plain s (dispatch base site s) := by
  unfold dispatch
  exact ⟨(entered_effect site base s).gp,(entered_effect site base s).tp⟩

theorem routed_fixed (base : Addr) (s : CPU) : Plain s (routed base s) :=
  ⟨(route_status s).regs _,(route_status s).regs _⟩

theorem Entry.launch_fixed (p : Entry l msg dst base a) : Plain a (launch base a) := by
  have clear : Plain a (cleared a) := ⟨p.capture.gp,p.capture.tp⟩
  exact clear.trans (dispatch_fixed .aggregate base _)

theorem Visit.follow {extra : Log} {last : Machine} (h : Visit ctx m a log n s x)
    (r : Segment ctx log.length n x extra last t y) (f : Plain s t) :
    Visit ctx m a (log ++ extra) last t y := by
  refine ⟨h.path.follow ?_,h.fixed.trans f⟩
  rw [Nat.zero_add];exact r

theorem Visit.walk (h : Visit ctx m a log n s x) (p : Entry l msg dst base a)
    (ready : AccessReady base sc a) (effect : Effect l (stack a) (memory a) (memory s))
    (r : Replay base s e t) (f : Plain s t) :
    ∃ last y, Visit ctx m a (log ++ nativeEvents e) last t y := by
  have access : AccessReady base sc s := ready.keep effect.access.perms
  obtain ⟨last,y,path⟩ := h.path.advance (access.realize (p.image s effect) r)
  exact ⟨last,y,path,h.fixed.trans f⟩

theorem Entry.visit (p : Entry l msg dst base a)
    (ready : AccessReady base sc a) (ctx : Ambient sc) (board : ScalarBoard m)
    (state : StateAgrees m a) (r : Replay base a e (launch base a)) :
    ∃ n x, Visit ctx m a (nativeEvents e) n (launch base a) x := by
  obtain ⟨n,x,walk,live,sys,acc⟩ := (ready.realize (ctx := ctx) (p.image _ (.refl ..)) r).run
    0 ⟨board,state,.refl _ _⟩
  exact ⟨n,x,⟨walk,live,sys,acc⟩,p.launch_fixed⟩

#print axioms Same.stack_eq
#print axioms dispatch_fixed
#print axioms routed_fixed
#print axioms Entry.launch_fixed
#print axioms Visit.follow
#print axioms Visit.walk
#print axioms Entry.visit

end Crypto.BlsFastVerify.RISCV64.Stages
