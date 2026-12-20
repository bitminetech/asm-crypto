import Proofs.BlsFastAggregateVerifyCached.RISCVScreen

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

structure ScanAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (sc : BorrowScope) (a : CPU) : Prop
    extends LoopSite l msg dst base sc a where
  scanReads : Scan.Reads a ((stack a).body+96#64)

variable (h : ScanAccess l msg dst base sc a) (g : ScanAccess l msg dst base sc b)

include h in
theorem ScanAccess.path (pc : s.pc = base+386#64)
    (r : Resident l msg a n 0 s) (data : SumState l (stack a) (memory a) keys c point (memory s)) :
    Replay base s (Scan.scanLog s) (Scan.tested s) ∧
    Screened l msg base a keys n c point (Scan.tested s) := by
  have rd : Scan.Reads s (s.reg 2#5+96#64) := by
    rw [r.sp]
    exact fun i hi => retained_access data.effect.access _ (h.scanReads i hi)
  exact ⟨Scan.path s pc (h.entry.image s data.effect) (h.entry.code s data.effect) rd,
    screen pc r data (Scan.result s)⟩

include h g in
theorem ScanAccess.pair (same : a.reg 2#5 = b.reg 2#5) (left : Finished l msg base a keys (some point) c s)
    (other : Finished l msg base b keys (some point) d t) :
    ∃ e, List.length e = 34 ∧ Replay base s e (Scan.tested s) ∧
      Replay base t e (Scan.tested t) ∧
      (∃ n, Screened l msg base a keys n c point (Scan.tested s)) ∧
      (∃ m, Screened l msg base b keys m d point (Scan.tested t)) := by
  cases left with
  | sum pc r data =>
    cases other with
    | sum site f info =>
      obtain ⟨p,u⟩ := h.path pc r data
      obtain ⟨w,z⟩ := g.path site f info
      have sp : s.reg 2#5 = t.reg 2#5 := r.sp.trans ((by unfold stack;rw [same] : (stack a).body = (stack b).body).trans f.sp.symm)
      obtain ⟨eq,len⟩ := Scan.public_log (pc.trans site.symm) sp
      exact ⟨_,len,p,eq.symm ▸ w,⟨_,u⟩,⟨_,z⟩⟩

#print axioms ScanAccess.path
#print axioms ScanAccess.pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
