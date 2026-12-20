import Proofs.BlsCoreVerifyPoint.RISCVSetup
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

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

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid)
open Crypto.BlsMillerLoop (flip)
open Crypto.BlsHashToG2Point (Footprint savedAt)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
open Crypto.BlsHashToG2Point.RISCV64.Stages (Supply HashImage Initial Inputs CofactorSpace)

variable {top : Addr} {ctx : Context} {g : Grant l.hash ctx top} {sc : BorrowScope}

open Crypto.BlsHashToG2Point.RISCV64.Stages (suffixBound serial_pair)

structure CachedResources (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Addr) (sc : BorrowScope) (g : Grant l.hash ctx top) (a : CPU) : Prop where
  literal : dst.region.base = base + BitVec.ofInt 64 riscvDstDelta
  aligned : a.reg 1 &&& ~~~(1#64) = a.reg 1
  save : ∀ slot ∈ frameSlots,
    (Access.write (reservedStack a 16 + savedOffset 16 slot) .double).permitted a.mem = true
  restore : ∀ slot ∈ frameSlots,
    (Access.read ((stack a).body + savedOffset 16 slot) .double).permitted a.mem = true
  output : (Access.write l.valid .double).permitted a.mem = true
  header : (Access.write l.work.base .double).permitted a.mem = true
  test : (Access.read (stack a).body .double).permitted a.mem = true
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → CodeLoadedAt base s
  code : ∀ s, Effect l (stack a) (memory a) (memory s) → CodeGrants riscvInstructions base s
  topEq : top = savedAt (stack a).child 112
  materials : Materials l base a
  parse : ParserSite (parserBase base) (launch base a)
  group : ∀ {s}, Arrived l msg base a s .group →
    GroupSite (groupBase base) s
  negate : ∀ {s}, Arrived l msg base a s .negate →
    NegSite (negBase base) s
  hash : ∀ {s}, Arrived l msg base a s .hash →
    HashSite l msg dst (hashBase base) sc g s
  pair : ∀ {s}, Arrived l msg base a s .pair → PairSite l (stack a) sc s
  ram : CofactorSpace l.hash (hashBase base) top sc
  board : ∀ (entry : Entry l msg dst base a), ∀ {s} (h : Arrived l msg base a s .group) (ok : Parsed l (wire l (memory a)) (memory s)),
    Nonempty (group_call entry h.landing ok (group h)).Environment

theorem CachedResources.setup (p : CachedResources l msg dst base sc g a)
    (inputs : Arguments l (stack a) msg dst) (data : Contents l msg dst (memory a))
    (regs : EntryRegs l msg base a)
    (valid : BlsG1Neg.Valid (BlsG1Double.readPoint (memory a) l.point)) :
    Setup l msg dst base sc g a := by
  have e : Entry l msg dst base a :=
    ⟨inputs,data,regs,valid,p.literal,p.aligned,p.save,p.restore,p.output,p.header,p.test,p.image,p.code⟩
  exact ⟨e,p.topEq,p.materials,p.parse,p.group,p.negate,p.hash,p.pair,p.ram,p.board e⟩

#print axioms CachedResources.setup

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
