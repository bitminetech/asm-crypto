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

theorem add_included (h : Nested c s .add) (x : s.regs.get .rdi = loc c.cpu src)
    (y : s.regs.get .rsi = loc c.cpu other) (z : s.regs.get .rdx = loc c.cpu dst)
    (w : dst ≠ .input) :
    Included (BlsG2Add.X86_64.scopeAt (target base .add) s) (scopeAt base c.cpu) := by
  let input (i : Bool) := if i then other else src
  have inputs (i : Bool) : BlsG2Add.source (BlsG2Add.X86_64.layout s) i = loc c.cpu (input i) := by
    cases i
    · exact x
    · exact y
  have out : (BlsG2Add.X86_64.layout s).destination = loc c.cpu dst := z
  have excl (p : Val) (e : (BlsG2Add.X86_64.scopeAt (target base .add) s).exclusive p) : (scopeAt base c.cpu).exclusive p := by
    rcases e with a|b
    · rw [out] at a;exact .inr ⟨dst,w,a⟩
    · exact .inl (h.inside p b)
  refine ⟨?_,excl⟩
  rintro p (sh|ex)
  · rcases sh with code|arith|one|incoming|⟨i,a⟩
    · exact .inl (h.shared p (.inl code))
    · exact .inl (h.shared p (.inr (.inl arith)))
    · exact .inl (h.shared p (.inr (.inr (.inr one))))
    · exact .inr (.inl (h.linkInside p incoming))
    · rw [inputs] at a;exact c.held (input i) p a
  · exact .inr (excl p ex)

def addResources (h : Nested c s .add) (x : s.regs.get .rdi = loc c.cpu src)
    (y : s.regs.get .rsi = loc c.cpu other) (z : s.regs.get .rdx = loc c.cpu dst)
    (ad : src ≠ dst) (bd : other ≠ dst) (w : dst ≠ .input)
    (left : Holds (byteView s.mem) (loc c.cpu src) q) (right : Holds (byteView s.mem) (loc c.cpu other) r) :
    BlsG2Add.X86_64.Resources (target base .add) := by
  let input (i : Bool) := if i then other else src
  have inputs (i : Bool) : BlsG2Add.source (BlsG2Add.X86_64.layout s) i = loc c.cpu (input i) := by
    cases i
    · exact x
    · exact y
  have out : (BlsG2Add.X86_64.layout s).destination = loc c.cpu dst := z
  have tab : BlsG2Add.X86_64.CofactorTables (target base .add) s c.authority := h.tables
  have sep (i : Bool) : dst ≠ input i := by cases i;exact ad.symm;exact bd.symm
  exact {
    cpu := s
    live := h.live
    authority := c.authority
    pc := h.pc
    sourceValid := fun i => by rw [inputs];exact c.layout.valid (input i)
    outputValid := by rw [out];exact c.layout.valid dst
    stackValid := h.valid
    stackArithmetic := fun op => h.publicStack (fun p a => h.shared p (.inr (.inl ⟨op,a⟩)))
    outArithmetic := fun op => by
      rw [out];exact h.publicSlot w (fun p a => h.shared p (.inr (.inl ⟨op,a⟩)))
    stackSource := fun i => by rw [inputs];exact h.apart (input i)
    stackOutput := by rw [out];exact h.apart dst
    stackPool := h.publicStack (fun p a => h.shared p (.inr (.inr (.inl a))))
    stackCode := fun i => h.publicStack (fun p a => h.shared p (.inl ⟨i,a⟩))
    outPool := by rw [out];exact h.publicSlot w (fun p a => h.shared p (.inr (.inr (.inl a))))
    outCode := fun i => by rw [out];exact h.publicSlot w (fun p a => h.shared p (.inl ⟨i,a⟩))
    disjoint := fun i => by rw [out,inputs];exact c.layout.apart dst (input i) (sep i)
    readSource := fun i => by rw [inputs];exact c.reads (input i)
    readStack := h.readStack
    writeStack := h.writeStack
    writeOutput := by rw [out];exact h.writeSlot w
    alignedStack := h.aligned
    returnCanonical := h.canonicalLink
    alignedSource := fun i => by rw [inputs];exact c.layout.aligned (input i)
    alignedOutput := by rw [out];exact c.layout.aligned dst
    canonicalInput := by
      intro b i
      unfold BlsG2Add.inputValue BlsG2Add.inputSlot
      rw [inputs]
      cases b
      · exact left.canonical i
      · exact right.canonical i
    stackOne := h.publicStack (fun p a => h.shared p (.inr (.inr (.inr a))))
    outOne := by rw [out];exact h.publicSlot w (fun p a => h.shared p (.inr (.inr (.inr a))))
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
    doubleCanonical := tab.doubleCanonical
    doubleReturnCanonical := tab.doubleReturnCanonical
    resumeCanonical := tab.resumeCanonical
    modulusMatches := tab.modulusMatches
    inverseMatches := tab.inverseMatches
    oneValid := tab.oneValid
    readOne := tab.readOne
    oneMatches := tab.oneMatches
  }

#print axioms addResources

end Crypto.BlsClearCofactor.X86_64
