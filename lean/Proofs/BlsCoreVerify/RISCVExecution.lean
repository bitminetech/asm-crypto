import Proofs.BlsCoreVerify.RISCVBeforeKey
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

structure Platform (l : Layout) (msg : Input l.hash l.msg) (base top : Addr)
    (sc : BorrowScope) (a : CPU) where
  images : Images l msg base top sc
  aligned : (a.reg 2#5).toNat % 16 = 0
  validation : ∀ {s x}, AtKey l msg base a s → BorrowAgreement sc.protected s x →
    ValidationImage (keyBase base) sc x

structure Execution (base : Addr) (ctx : Ambient sc) (m : Machine) (a : CPU)
    (log : Log) (n : Machine) (s x : CPU) : Prop where
  run : Scheduled ctx 0 m a log n x
  live : Live sc n s x
  system : SystemRegistersAgree m n
  rights : Allowed sc log
  fixed : BlsXmd.RISCV64.Plain a s
  ready : AccessReady base sc s

theorem Setup.start_path (p : Setup l msg dst base sc g a) (inc : Included c.sc sc)
    (board : ScalarBoard m) (state : StateAgrees m a) (ready : AccessReady base sc a)
    (sites : Platform l msg base top sc a) (ctx : Ambient sc)
    (path : Journey base sc g msg dst a log s) :
    ∃ n x, Execution base ctx m a log n s x := by
  obtain ⟨step,keep⟩ := path.realize (ctx := ctx) inc sites.images p.ram ready
  obtain ⟨n,x,run,live,sys,rights⟩ := step.run 0 ⟨board,state,.refl _ _⟩
  exact ⟨n,x,run,live,sys,rights,path.fixed,keep⟩

theorem Execution.advance {extra : Log} {last : Machine}
    (h : Execution base ctx m a log n s x)
    (run : Scheduled ctx log.length n x extra last y) (live : Live sc last t y)
    (sys : SystemRegistersAgree n last) (access : Allowed sc extra)
    (fixed : BlsXmd.RISCV64.Plain s t) (ready : AccessReady base sc t) :
    Execution base ctx m a (log ++ extra) last t y :=
  ⟨h.run.append (by rw [Nat.zero_add];exact run),live,h.system.trans sys,
    fun row hr => (List.mem_append.mp hr).elim (h.rights row) (access row),h.fixed.trans fixed,ready⟩

theorem Execution.follow {extra : Log} (h : Execution base ctx m a log n s x)
    (p : Setup l msg dst base sc g a) (inc : Included c.sc sc)
    (sites : Platform l msg base top sc a) (path : Journey base sc g msg dst s extra t) :
    ∃ last y, Execution base ctx m a (log ++ extra) last t y := by
  obtain ⟨step,keep⟩ := path.realize (ctx := ctx) inc sites.images p.ram h.ready
  obtain ⟨last,y,run,live,sys,rights⟩ := step.run log.length h.live
  exact ⟨last,y,h.advance run live sys rights path.fixed keep⟩

theorem Execution.key_step {last : Machine}
    (h : Execution base ctx m a log n s x) (p : Entry l msg dst base a)
    (start : AtKey l msg base a s) (image : ValidationImage (keyBase base) sc x)
    (path : BlsKeyValidatePoint.RISCV64.Path (scopeAt (keyBase base) x)
      (nested ctx image.included log.length).schedule 0 n x e last y)
    (result : BlsKeyValidatePoint.RISCV64.Result (keyBase base) x y) :
    ∃ u, Execution base ctx m a (log ++ nativeEvents e) last u y ∧ KeyDecision l msg base a u := by
  obtain ⟨decision,fixed,keep⟩ := start.verified p h.live image path result
  obtain ⟨run,live,access⟩ := key_resumed image.included h.live path
  exact ⟨_,h.advance run live path.system access fixed (keep h.ready),decision⟩

#print axioms Setup.start_path
#print axioms Execution.advance
#print axioms Execution.follow
#print axioms Execution.key_step

end Crypto.BlsCoreVerify.RISCV64.Stages
