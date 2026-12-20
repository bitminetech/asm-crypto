import Proofs.BlsFastAggregateVerifyCached.RISCVCorePlan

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
variable {sc : BorrowScope}

open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
variable {top : Address} {ctx : Context} {g : l.fits → Grant l.hash ctx top}

open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree ScalarBoard)
open Crypto.BlsClearCofactor.RISCV64 (Live Ambient Included Trace)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsCoreVerify.RISCV64.Stages (Allowed Log Realized Scheduled ValidationImage)
variable {left right : Ambient sc}

structure CoreScope (l : Layout) (msg : Input l.hash l.msg) (base top : Addr) (sc : BorrowScope)
    (c : Context) where
  inc : Included c.sc sc
  images : ∀ k : Stack, BlsCoreVerifyPoint.RISCV64.Stages.Images (l.core k) msg (base + BitVec.ofInt 64 CallSite.core.delta) top sc

structure Full (env : Ambient sc) (p : Snapshot) (e : Log) (q : Snapshot) : Prop where
  tick : q.tick = p.tick + e.length
  run : Scheduled env p.tick p.machine p.actual e q.machine q.actual
  live : q.live sc
  system : SystemRegistersAgree p.machine q.machine
  allowed : Allowed sc e

variable {u w y : Snapshot} {e f : Log}

theorem Full.append (first : Full left u e w) (next : Full left w f y) :
    Full left u (e ++ f) y := by
  refine ⟨?_,.append first.run (first.tick ▸ next.run),next.live,first.system.trans next.system,?_⟩
  · rw [List.length_append,next.tick,first.tick,Nat.add_assoc]
  · exact fun row h => (List.mem_append.mp h).elim (first.allowed row) (next.allowed row)

theorem Segment.full {trace : Trace} (z : Segment left u trace w) : Full left u (nativeEvents trace) w :=
  ⟨z.tick,z.run,z.live,z.system,z.allowed⟩

theorem core_schedule {i m start last stop}
    (z : BlsCoreVerifyPoint.RISCV64.Stages.Scheduled left i m start e last stop) :
    Scheduled left i m start e last stop := by
  induction z with
  | native p => exact .native p
  | hash p => exact .hash p
  | pairing p => exact .pairing p
  | append _ _ h k => exact .append h k

theorem Setup.run_core (p : Setup l msg dst base sc g a) (env : CoreScope l msg base top sc ctx) (fit : l.fits)
    (z : Checking l msg base a n keys c point s t) (live : u.live sc) (atEntry : u.cpu = t)
    {out : CPU} (run : BlsCoreVerifyPoint.RISCV64.Stages.Journey (l := l.core (stack a)) (base + BitVec.ofInt 64 CallSite.core.delta) sc (g fit) msg dst t e out) :
    ∃ w, Full left u e w ∧ w.cpu = out := by
  have ready : BlsCoreVerifyPoint.RISCV64.Stages.AccessReady (base + BitVec.ofInt 64 CallSite.core.delta) sc t := by
    have same : t.mem.perm = a.mem.perm := z.data.effect.access.1
    refine ⟨p.access.grants.keep same,?_⟩
    rw [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (congrFun same)]
    exact p.coreExec
  have step := (run.realize (ctx := left) env.inc (env.images (stack a)) (p.core fit z).ram ready).1
  rw [← atEntry] at step
  obtain ⟨m,b,trace,alive,sys,ok⟩ := step.run u.tick live
  exact ⟨⟨_,m,out,b⟩,⟨rfl,core_schedule trace,alive,sys,ok⟩,rfl⟩

#print axioms Full.append
#print axioms Segment.full
#print axioms core_schedule
#print axioms Setup.run_core

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
