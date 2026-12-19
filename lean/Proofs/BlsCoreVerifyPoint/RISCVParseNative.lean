import Proofs.BlsCoreVerifyPoint.RISCVParserSite

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

open Crypto.BlsG2Uncompress.RISCV64 (callerBytes PairedInput)

open Crypto.BlsG2Uncompress.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp6Mul.RISCV64 (view restore_replay)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_poly restore_power)

theorem restore_walk {sc : BorrowScope} {events : List (List Access)} (run : Walk s events t)
    {full : CPU} (small : s = view sc full) :
    ∃ raw, t = view sc raw ∧ BlsG2Uncompress.RISCV64.Stable full raw ∧
      ∀ p, ¬sc.exclusive p → raw.mem.cells p = full.mem.cells p := by
  induction run generalizing full with
  | nil => exact ⟨full,small,.refl _,fun _ _ => rfl⟩
  | scalar _ _ path =>
    obtain ⟨raw,replay,seen,frame⟩ := restore_replay path full small
    exact ⟨raw,seen,linked_stable replay,frame⟩
  | poly _ _ path =>
    obtain ⟨raw,replay,seen,frame⟩ := restore_poly path full small
    exact ⟨raw,seen,poly_stable replay,frame⟩
  | power _ path =>
    obtain ⟨raw,replay,seen,frame⟩ := restore_power path full small
    exact ⟨raw,seen,power_stable replay,frame⟩
  | inverse path =>
    cases path with
    | run c run =>
      obtain ⟨raw,replay,seen,frame⟩ := lift_inverse run small
      exact ⟨raw,seen,inverse_stable replay.full,frame⟩
  | append _ _ first last =>
    obtain ⟨mid,seen,stable,f⟩ := first small
    obtain ⟨out,done,after,g⟩ := last seen
    exact ⟨out,done,stable.trans after,fun p h => (g p h).trans (f p h)⟩

structure ParseRun (base : Addr) (s : CPU) (e : List (List Access)) (t : CPU) : Prop where
  run : Walk (proofView base s) e (view (scope base s) t)
  stable : BlsG2Uncompress.RISCV64.Stable s t
  frame : ∀ p, ¬(scope base s).exclusive p → t.mem.cells p = s.mem.cells p
  fixed : BlsG2Uncompress.RISCV64.Fixed s t

structure ParseAnswer (s t : CPU) : Prop where
  returned : ReturnedTo s t
  status : t.reg 10#5 = BlsG2Uncompress.status (callerBytes s)
  point : ∀ p, BlsG2Uncompress.reference (callerBytes s) = some p →
    BlsG2Double.readPoint t.mem (s.reg 11#5) = p

theorem parse_answer (c : Invocation base) (h : ImageResult c t) : ParseAnswer c.cpu t :=
  ⟨⟨h.returned,h.result.stack,h.abi.saved 2,h.abi.saved 3,h.abi.saved 4,h.abi.saved 5,h.abi.saved 6⟩,
    h.result.status,h.result.coordinates⟩

theorem parse_full (c : Invocation base) {e : List (List Access)}
    (path : Walk (proofView base c.cpu) e s) (h : SerialDone (proofView base c.cpu) s) :
    ∃ t, ParseRun base c.cpu e t ∧ ParseAnswer c.cpu t := by
  obtain ⟨raw,seen,stable,frame⟩ := restore_walk (sc := scope base c.cpu) path (full := c.cpu) rfl
  exact ⟨raw,⟨seen ▸ path,stable,frame,by rw [seen] at h;exact h.fixed⟩,parse_answer c (transport c h seen (.refl _ _) frame)⟩

theorem parser_native (x y : Invocation base) (same : PairedInput x.cpu y.cpu) :
    ∃ e u v, e.length ≤ instructionBound ∧ ParseRun base x.cpu e u ∧ ParseRun base y.cpu e v ∧
      ParseAnswer x.cpu u ∧ ParseAnswer y.cpu v := by
  obtain ⟨left⟩ := x.start
  obtain ⟨right⟩ := y.start
  obtain ⟨_,_,_,len,p,q,a,b⟩ := serial_paired left right (same.project base)
  obtain ⟨u,first,l⟩ := parse_full x (p.walk x.wrapper left) a
  obtain ⟨v,last,r⟩ := parse_full y (q.walk y.wrapper right) b
  exact ⟨_,u,v,len,first,last,l,r⟩

#print axioms restore_walk
#print axioms parse_answer
#print axioms parse_full
#print axioms parser_native

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
