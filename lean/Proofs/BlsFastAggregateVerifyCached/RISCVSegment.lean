import Proofs.BlsFastAggregateVerifyCached.RISCVAmbient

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

structure Snapshot where
  tick : Nat
  machine : Machine
  cpu : CPU
  actual : CPU

def Snapshot.live (p : Snapshot) (sc : BorrowScope) :=
  Live sc p.machine p.cpu p.actual

structure Segment (ctx : Ambient sc) (p : Snapshot) (e : Trace) (q : Snapshot) : Prop where
  tick : q.tick = p.tick + (nativeEvents e).length
  run : Scheduled ctx p.tick p.machine p.actual (nativeEvents e) q.machine q.actual
  live : q.live sc
  system : SystemRegistersAgree p.machine q.machine
  allowed : Allowed sc (nativeEvents e)

variable {p u w : Snapshot} {e f : Trace}

theorem Segment.append (first : Segment ctx p e u) (second : Segment ctx u f w) :
    Segment ctx p (e ++ f) w := by
  have eq : nativeEvents (e ++ f) = nativeEvents e ++ nativeEvents f := List.map_append
  refine ⟨?_,?_,second.live,first.system.trans second.system,?_⟩
  · rw [eq,List.length_append,second.tick,first.tick,Nat.add_assoc]
  · rw [eq]
    exact .append first.run (first.tick ▸ second.run)
  · rw [eq]
    exact fun row h => (List.mem_append.mp h).elim (first.allowed row) (second.allowed row)

theorem Segment.empty (live : p.live sc) : Segment ctx p [] p := by
  refine ⟨rfl,.native (.nil ..),live,?_,?_⟩
  · exact fun _ _ => rfl
  · intro row hit
    cases hit

theorem Segment.realize (live : p.live sc) (path : Realized ctx p.cpu (nativeEvents e) t) :
    ∃ u, Segment ctx p e u ∧ u.cpu = t := by
  obtain ⟨m,b,r,n,sys,held⟩ := path.run p.tick live
  exact ⟨⟨_,m,t,b⟩,⟨rfl,r,n,sys,held⟩,rfl⟩

theorem Segment.child {m : Machine} (step : KeyStep ctx p.tick p.machine p.actual e m s t) :
    Segment ctx p e ⟨p.tick+(nativeEvents e).length,m,s,t⟩ :=
  ⟨rfl,step.run,step.live,step.system,step.allowed⟩

structure LoopSite (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST) (base : Addr)
    (sc : BorrowScope) (a : CPU) : Prop extends RoundAccess l msg dst base a where
  access : AccessReady base sc a
  aligned : (a.reg 2#5).toNat % 16 = 0
  validation : ∀ {keys c n i j p s t x}, l.table.reads i →
    Validating l msg base a n i j keys c p s t → BorrowAgreement sc.protected t x →
      ValidationImage (validator base) sc x
  addition : ∀ {keys c n i j p q s t x}, l.table.reads i →
    Adding l msg base a n i j keys c p q s t → BorrowAgreement sc.protected t x →
      AddSite (adder base) sc x

theorem LoopSite.realize (h : LoopSite l msg dst base sc a) (ctx : Ambient sc)
    (live : p.live sc) (eff : Effect l (stack a) (memory a) (memory p.cpu))
    (path : Replay base p.cpu e t) :
    ∃ u, Segment ctx p e u ∧ u.cpu = t :=
  Segment.realize live ((h.access.keep eff.access.1).realize (h.entry.image p.cpu eff) path)

def walk (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (ctx : Ambient sc)
    (a : CPU) (keys : KeyTable) : Walk Snapshot (List Access) where
  path := Segment ctx
  append := Segment.append
  ready n tail point c p := p.live sc ∧ LoopTop l msg base a keys n tail point c p.cpu
  done point c p := p.live sc ∧ Finished l msg base a keys point c p.cpu
  nil := fun h => Segment.empty h.1

#print axioms Segment.append
#print axioms Segment.empty
#print axioms Segment.realize
#print axioms Segment.child
#print axioms LoopSite.realize

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
