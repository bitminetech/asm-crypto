import Proofs.BlsCoreVerifyPoint.RISCVParseNative

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages.G2

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open EthLib.Cryptography.Bls.Signatures (DST)

variable {b : CPU}

open Crypto.BlsG2Uncompress.RISCV64 (callerBytes PairedInput)

open Crypto.BlsG2Uncompress.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp6Mul.RISCV64 (view restore_replay)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_poly restore_power)

structure ReturnedTo (s t : CPU) : Prop where
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  key : t.reg 9#5 = s.reg 9#5
  message : t.reg 18#5 = s.reg 18#5
  signature : t.reg 19#5 = s.reg 19#5
  work : t.reg 20#5 = s.reg 20#5
  output : t.reg 21#5 = s.reg 21#5
  index : t.reg 22#5 = s.reg 22#5
  offset : t.reg 23#5 = s.reg 23#5


structure ParseRun (base : Addr) (s : CPU) (e : List (List Access)) (t : CPU) : Prop where
  run : BlsG2Uncompress.RISCV64.Walk (proofView base s) e (view (scope base s) t)
  stable : BlsG2Uncompress.RISCV64.Stable s t
  frame : ∀ p, ¬(scope base s).exclusive p → t.mem.cells p = s.mem.cells p
  fixed : BlsG2Uncompress.RISCV64.Fixed s t

structure ParseAnswer (s t : CPU) : Prop where
  returned : ReturnedTo s t
  status : t.reg 10#5 = BlsG2Uncompress.status (callerBytes s)
  point : ∀ p, BlsG2Uncompress.reference (callerBytes s) = some p →
    BlsG2Double.readPoint t.mem (s.reg 11#5) = p

theorem parse_answer (c : Invocation base) (h : ImageResult c t) : ParseAnswer c.cpu t :=
  ⟨⟨h.returned,h.result.stack,h.abi.saved 2,h.abi.saved 3,h.abi.saved 4,h.abi.saved 5,h.abi.saved 6,h.abi.saved 7,h.abi.saved 8⟩,
    h.result.status,h.result.coordinates⟩

theorem parse_full (c : Invocation base) {e : List (List Access)}
    (path : BlsG2Uncompress.RISCV64.Walk (proofView base c.cpu) e s) (h : SerialDone (proofView base c.cpu) s) :
    ∃ t, ParseRun base c.cpu e t ∧ ParseAnswer c.cpu t := by
  obtain ⟨raw,seen,stable,frame⟩ := BlsCoreVerifyPoint.RISCV64.Stages.restore_walk (sc := scope base c.cpu) path (full := c.cpu) rfl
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

#print axioms parse_answer
#print axioms parse_full
#print axioms parser_native

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages.G2
