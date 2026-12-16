import Proofs.BlsClearCofactor.X86Grants

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsClearCofactor.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsClearCofactorImage
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)


open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.BlsG2Double.X86_64 (hasADX)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.BlsG2Mul (Canonical Holds)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base : Val} {a b : Authority} {s t u : Cpu} {e f : Trace} {wide : BorrowScope}

open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
variable {k : Callee}

open Crypto.BlsG2Mul.Standard.X86_64 (CanRead CanWrite)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

variable {c d : Resources base} {i j : Slot} {r : Region} {n : Site}



variable {src other dst : Slot} {q r : EthLib.Cryptography.Bls.G2}

open Crypto.BlsG2Neg.X86_64 (source destination scope)

theorem neg_included (h : Nested c s .neg) (x : source s = loc c.cpu src)
    (y : destination s = loc c.cpu dst) (w : dst ≠ .input) :
    Included (BlsG2Neg.X86_64.scope (target base .neg) s) (scopeAt base c.cpu) := by
  have write (p : Val) (e : (BlsG2Neg.X86_64.scope (target base .neg) s).exclusive p) :
      (scopeAt base c.cpu).exclusive p := by
    rcases e with a|b
    · rw [y] at a; exact .inr ⟨dst,w,a⟩
    · exact .inl (h.inside p b)
  refine ⟨?_,write⟩
  rintro p ((code|pool|⟨a,_⟩|inc)|e)
  · exact .inl (h.shared p (.inl code))
  · exact .inl (h.shared p (.inr pool))
  · rw [x] at a;exact c.held src p a
  · exact .inr (.inl (h.linkInside p inc))
  · exact .inr (write p e)

def negResources (h : Nested c s .neg) (x : source s = loc c.cpu src)
    (y : destination s = loc c.cpu dst) (ne : src ≠ dst) (w : dst ≠ .input)
    (arg : Holds (byteView s.mem) (loc c.cpu src) q) :
    BlsG2Neg.X86_64.Invocation (target base .neg) := by
  have sub := neg_included h x y w
  have tab : BlsG2Neg.X86_64.CofactorTables (target base .neg) s c.authority := h.tables
  exact {
    cpu := s
    live := h.live
    callerAuthority := c.authority
    pc := h.pc
    stackAligned := h.aligned
    stackRoom := h.available
    sourceAligned := by rw [x];exact c.layout.aligned src
    destinationAligned := by rw [y];exact c.layout.aligned dst
    returnCanonical := h.canonicalLink
    sourceExtent := by rw [x];exact c.layout.valid src
    destinationExtent := by rw [y];exact c.layout.valid dst
    frameExtent := h.valid
    point := by rw [x];exact BlsG2MulNegX.neg_input arg
    pointsDisjoint := by rw [x,y];exact c.layout.apart src dst ne
    frameSource := by rw [x];exact h.apart src
    frameDestination := by rw [y];exact h.apart dst
    separation := by
      intro p sh ex
      have a := c.separate p (sub.owned p ex)
      rcases sh with code|pool|⟨u,v⟩|inc
      · exact a (h.shared p (.inl code))
      · exact a (h.shared p (.inr pool))
      · rw [x] at u
        exact ex.elim v (fun f => h.apart src p ⟨f,u⟩)
      · rcases ex with d|f
        · rw [y] at d;exact h.slotLink dst p ⟨d,inc⟩
        · exact h.linkStack p ⟨f,inc⟩
    returnExtent := h.linkValid
    callerRead := by
      rintro p (u|inc|f|pool)
      · rw [x] at u;exact c.reads src p u
      · exact h.readLink p inc
      · exact h.readStack p f
      · exact tab.poolRead p pool
    callerWrite := fun p a => c.writes p (sub.owned p a)
    loadedImage := tab.loadedImage
    codeExtent := tab.codeExtent
    fpModulusExtent := tab.fpModulusExtent
    constants := tab.constants
    callerCode := tab.callerCode
  }

#print axioms negResources
end Crypto.BlsClearCofactor.X86_64
