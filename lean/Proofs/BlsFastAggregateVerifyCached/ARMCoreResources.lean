import Proofs.BlsCoreVerifyPoint.ARMSetup
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid)
open Crypto.BlsMillerLoop (flip)
open Crypto.BlsHashToG2Point (Footprint savedAt)
open Crypto.BlsXmd.ARM64 (Context)
open Crypto.BlsHashToG2Point.ARM64 (Grant)
open Crypto.BlsHashToG2Point.ARM64.Stages (Supply HashImage Initial Inputs)

variable {top : Address} {ctx : Context} {g : Grant l.hash ctx top}

open Crypto.BlsHashToG2Point.ARM64.Stages (suffixBound serial_pair)

structure CachedResources (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (g : Grant l.hash ctx top) (a : State) : Prop where
  literal : dst.region.base = base + BitVec.ofInt 64 arm64DstDelta
  aligned : a.spAligned = true
  frame : (a.sp - 96#64) &&& 15#64 = 0#64
  save : ∀ i : Fin 12, a.mem.canWrite (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  read : ∀ i : Fin 12, a.mem.canRead (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  output : a.mem.canWrite l.valid 8 = true
  header : a.mem.canWrite l.work.base 8 = true
  test : a.mem.canRead (stack a).body 8 = true
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → (imageAt base .wrapper).CodeLoaded s.mem
  materials : Materials l base a
  parse : ParserSite (parserBase base) (launch a)
  group : ∀ {s}, Arrived l msg base a s .group →
    GroupSite (groupBase base) s
  negate : ∀ {s}, Arrived l msg base a s .negate →
    NegSite (negBase base) s
  hash : ∀ {s}, Arrived l msg base a s .hash →
    HashSite l msg dst (hashBase base) g s
  pair : ∀ {s}, Arrived l msg base a s .pair → PairSite l (stack a) s

theorem CachedResources.setup (p : CachedResources l msg dst base g a)
    (inputs : Arguments l (stack a) msg dst) (data : Contents l msg dst (memory a))
    (regs : EntryRegs l msg base a)
    (valid : BlsG1Neg.Valid (BlsG1Double.readPoint (memory a) l.point)) :
    Setup l msg dst base g a := by
  have e : Entry l msg dst base a :=
    ⟨inputs,data,regs,valid,p.literal,p.aligned,p.frame,p.save,p.read,p.output,p.header,p.test,p.image⟩
  exact ⟨e,p.materials,p.parse,p.group,p.negate,p.hash,p.pair⟩

#print axioms CachedResources.setup

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
