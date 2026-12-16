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

theorem double_included (h : Nested c s .double) (x : s.regs.get .rdi = loc c.cpu src)
    (z : s.regs.get .rsi = loc c.cpu dst)
    (w : dst ≠ .input) :
    Included (BlsG2Double.X86_64.scopeAt (target base .double) s) (scopeAt base c.cpu) := by
  have inputs : (BlsG2Double.X86_64.layout s).source = loc c.cpu src := x
  have out : (BlsG2Double.X86_64.layout s).destination = loc c.cpu dst := z
  have excl (p : Val) (e : (BlsG2Double.X86_64.scopeAt (target base .double) s).exclusive p) : (scopeAt base c.cpu).exclusive p := by
    rcases e with a|b
    · rw [out] at a;exact .inr ⟨dst,w,a⟩
    · exact .inl (h.inside p b)
  refine ⟨?_,excl⟩
  rintro p (sh|ex)
  · rcases sh with code|arith|incoming|a
    · exact .inl (h.shared p (.inl code))
    · exact .inl (h.shared p (.inr (.inl arith)))
    · exact .inr (.inl (h.linkInside p incoming))
    · rw [inputs] at a;exact c.held src p a
  · exact .inr (excl p ex)

def doubleResources (h : Nested c s .double) (x : s.regs.get .rdi = loc c.cpu src)
    (z : s.regs.get .rsi = loc c.cpu dst)
    (ad : src ≠ dst) (w : dst ≠ .input)
    (left : Holds (byteView s.mem) (loc c.cpu src) q) :
    BlsG2Double.X86_64.Resources (target base .double) := by
  have inputs : (BlsG2Double.X86_64.layout s).source = loc c.cpu src := x
  have out : (BlsG2Double.X86_64.layout s).destination = loc c.cpu dst := z
  have tab : BlsG2Double.X86_64.CofactorTables (target base .double) s c.authority := h.tables

  exact {
    cpu := s
    live := h.live
    authority := c.authority
    pc := h.pc
    sourceValid := by rw [inputs];exact c.layout.valid src
    outputValid := by rw [out];exact c.layout.valid dst
    stackValid := h.valid
    stackArithmetic := fun op => h.publicStack (fun p a => h.shared p (.inr (.inl ⟨op,a⟩)))
    outArithmetic := fun op => by
      rw [out];exact h.publicSlot w (fun p a => h.shared p (.inr (.inl ⟨op,a⟩)))
    stackSource := by rw [inputs];exact h.apart src
    stackOutput := by rw [out];exact h.apart dst
    stackPool := h.publicStack (fun p a => h.shared p (.inr (.inr a)))
    stackCode := fun i => h.publicStack (fun p a => h.shared p (.inl ⟨i,a⟩))
    outPool := by rw [out];exact h.publicSlot w (fun p a => h.shared p (.inr (.inr a)))
    outCode := fun i => by rw [out];exact h.publicSlot w (fun p a => h.shared p (.inl ⟨i,a⟩))
    aliases := by rw [out,inputs];exact c.layout.apart dst src ad.symm
    readSource := by rw [inputs];exact c.reads src
    readStack := h.readStack
    writeStack := h.writeStack
    writeOutput := by rw [out];exact h.writeSlot w
    alignedStack := h.aligned
    returnCanonical := h.canonicalLink
    alignedSource := by rw [inputs];exact c.layout.aligned src
    alignedOutput := by rw [out];exact c.layout.aligned dst
    canonicalInput := by
      intro i
      unfold BlsG2Double.inputValue BlsG2Double.inputSlot
      rw [inputs]
      exact left.canonical i

    linkValid := h.linkValid
    readLink := h.readLink
    stackLink := h.linkStack
    outLink := by rw [out];exact h.slotLink dst
    code := tab.code
    codeExtent := tab.codeExtent
    executeCode := tab.executeCode
    poolValid := tab.poolValid
    arithmeticValid := tab.arithmeticValid
    arithmeticModulus := tab.arithmeticModulus
    readArithmetic := tab.readArithmetic
    readPool := tab.readPool
    calleeCanonical := tab.calleeCanonical
    resumeCanonical := tab.resumeCanonical
    modulusMatches := tab.modulusMatches
    inverseMatches := tab.inverseMatches
  }

#print axioms doubleResources

end Crypto.BlsClearCofactor.X86_64
