import Proofs.BlsCoreVerify.RISCVSetup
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

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid)
open Crypto.BlsMillerLoop (flip)
open Crypto.BlsHashToG2Point (Footprint savedAt)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
open Crypto.BlsHashToG2Point.RISCV64.Stages (Supply HashImage Initial Inputs CofactorSpace)

variable {top : Addr} {ctx : Context} {g : Grant l.hash ctx top} {sc : BorrowScope}

open Crypto.BlsHashToG2Point.RISCV64.Stages (suffixBound serial_pair)



/-- Static site resources, memory permissions and literal placement for a nested call. -/
structure SiteForVerify (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Addr) (sc : BorrowScope) (g : Grant l.hash ctx top) (a : CPU) : Prop where
  literal : dst.region.base = base + BitVec.ofInt 64 riscvDstDelta
  save : ∀ slot ∈ frameSlots,
    (Access.write (reservedStack a 16 + savedOffset 16 slot) .double).permitted a.mem = true
  restore : ∀ slot ∈ frameSlots,
    (Access.read ((stack a).body + savedOffset 16 slot) .double).permitted a.mem = true
  output : (Access.write l.valid .double).permitted a.mem = true
  header : (Access.write l.work.base .double).permitted a.mem = true
  test : (Access.read (stack a).body .double).permitted a.mem = true
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → CodeLoadedAt base s
  code : ∀ s, Effect l (stack a) (memory a) (memory s) → CodeGrants riscvInstructions base s
  alignedReturn : (base + 290#64) &&& ~~~(1#64) = base + 290#64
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
  board : ∀ (entry : Entry l msg dst base a) {s} (h : Arrived l msg base a s .group) (ok : Parsed l (wire l (memory a)) (memory s)),
    Nonempty (group_call entry h.landing ok (group h)).Environment

theorem SiteForVerify.setup (h : SiteForVerify l msg dst base sc g a)
    (entry : Entry l msg dst base a) : Setup l msg dst base sc g a :=
  ⟨entry,h.topEq,h.materials,h.parse,h.group,h.negate,h.hash,h.pair,h.ram,h.board entry⟩

#print axioms SiteForVerify.setup

end Crypto.BlsCoreVerify.RISCV64.Stages
