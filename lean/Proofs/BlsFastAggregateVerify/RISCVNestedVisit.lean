import Proofs.BlsFastVerify.RISCVVisit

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

variable {origin origin₁ : CPU}

structure NestedVisit (ctx : Ambient sc) (m : Machine) (origin a : CPU) (log : Log) (n : Machine) (s x : CPU) : Prop where
  path : Segment ctx 0 m origin log n s x
  fixed : Plain a s

theorem NestedVisit.follow {extra : Log} {last : Machine} (h : NestedVisit ctx m origin a log n s x)
    (r : Segment ctx log.length n x extra last t y) (f : Plain s t) :
    NestedVisit ctx m origin a (log ++ extra) last t y := by
  refine ⟨h.path.follow ?_,h.fixed.trans f⟩
  rw [Nat.zero_add];exact r

theorem NestedVisit.walk (h : NestedVisit ctx m origin a log n s x) (p : Entry l msg dst base a)
    (ready : AccessReady base sc a) (effect : Effect l (stack a) (memory a) (memory s))
    (r : Replay base s e t) (f : Plain s t) :
    ∃ last y, NestedVisit ctx m origin a (log ++ nativeEvents e) last t y := by
  have access : AccessReady base sc s := ready.keep effect.access.perms
  obtain ⟨last,y,path⟩ := h.path.advance (access.realize (p.image s effect) r)
  exact ⟨last,y,path,h.fixed.trans f⟩

theorem Entry.prefixed (p : Entry l msg dst base a)
    (ready : AccessReady base sc a) (ctx : Ambient sc) (board : ScalarBoard m)
    (state : StateAgrees m origin) (front : Realized ctx origin log a) (r : Replay base a e (launch base a)) :
    ∃ n x, NestedVisit ctx m origin a (log ++ nativeEvents e) n (launch base a) x := by
  obtain ⟨n,x,walk,live,sys,acc⟩ := (front.append (ready.realize (ctx := ctx) (p.image _ (.refl ..)) r)).run
    0 ⟨board,state,.refl _ _⟩
  exact ⟨n,x,⟨walk,live,sys,acc⟩,p.launch_fixed⟩

#print axioms NestedVisit.follow
#print axioms NestedVisit.walk
#print axioms Entry.prefixed

end Crypto.BlsFastVerify.RISCV64.Stages
