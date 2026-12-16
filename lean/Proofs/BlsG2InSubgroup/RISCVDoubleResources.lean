import Proofs.BlsG2InSubgroup.RISCVWindows

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}

variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)

variable {c : Resources base} {src other dst : Slot} {q r : EthLib.Cryptography.Bls.G2}

theorem double_included (h : Nested c s .double) (x : s.reg 10 = loc c.cpu src)
    (z : s.reg 11 = loc c.cpu dst)
    (w : dst ≠ .input) :
    Included (BlsG2Double.RISCV64.scopeAt s) (scopeAt c.cpu) := by
  have inputs : (BlsG2Double.RISCV64.layout s).source = loc c.cpu src := x
  have out : (BlsG2Double.RISCV64.layout s).destination = loc c.cpu dst := z
  have excl (p : Addr) (e : (BlsG2Double.RISCV64.scopeAt s).exclusive p) : (scopeAt c.cpu).exclusive p := by
    rcases e with a|b
    · rw [out] at a;exact .inl (c.inStack dst w p (a))
    · exact .inl (h.inside p b)
  refine ⟨?_,excl⟩
  rintro p (sh|ex)
  · rcases sh with code|arith|a
    · exact .inl (h.shared p (.inl code))
    · exact .inl (h.shared p (.inr (.inl arith)))
    · rw [inputs] at a;exact c.held src p a
  · exact .inr (excl p ex)

def doubleResources (h : Nested c s .double) (x : s.reg 10 = loc c.cpu src)
    (z : s.reg 11 = loc c.cpu dst)
    (ad : src ≠ dst) (w : dst ≠ .input)
    (left : Holds s.mem (loc c.cpu src) q) :
    BlsG2Double.RISCV64.Caller (target c.cpu.pc .double) := by
  have inputs : (BlsG2Double.RISCV64.layout s).source = loc c.cpu src := x
  have out : (BlsG2Double.RISCV64.layout s).destination = loc c.cpu dst := z
  have tab : BlsG2Double.RISCV64.CofactorTables (target c.cpu.pc .double) s := h.tables

  exact {
    cpu := s
    pc := h.pc
    placed := tab.placed
    sourceValid := by rw [inputs];exact c.layout.valid src
    outputValid := by rw [out];exact c.layout.valid dst
    stackValid := h.valid
    poolValid := tab.poolValid
    codeValid := tab.codeValid
    arithmeticValid := tab.arithmeticValid
    stackArithmetic := fun op => h.publicStack (fun p a => h.shared p (.inr (.inl ⟨op,a⟩)))
    outArithmetic := fun op => by
      rw [out];exact h.publicSlot w (fun p a => h.shared p (.inr (.inl ⟨op,a⟩)))
    readArithmetic := fun op => h.poolRead (tab.arithmeticValid op) (tab.arithmeticAligned op)
      (fun _ a => .inl ⟨op,a⟩)
    arithmeticModulus := tab.arithmeticModulus
    stackSource := by rw [inputs];exact h.apart src
    stackOutput := by rw [out];exact h.apart dst
    stackPool := h.publicStack (fun p a => h.shared p (.inr (.inr a)))
    stackCode := fun i => h.publicStack (fun p a => h.shared p (.inl ⟨i,a⟩))
    outPool := by rw [out];exact h.publicSlot w (fun p a => h.shared p (.inr (.inr a)))
    outCode := fun i => by rw [out];exact h.publicSlot w (fun p a => h.shared p (.inl ⟨i,a⟩))
    aliases := by rw [out,inputs];exact c.layout.apart dst src ad.symm
    readSource := by rw [inputs];exact h.slotRead src
    readStack := h.stackRead
    readPool := h.poolRead tab.poolValid tab.poolAligned (fun _ a => .inr a)
    writeStack := h.stackWrite
    writeOutput := by rw [out];exact h.slotWrite w
    stackAligned := h.aligned
    returnAligned := h.link
    sourceAligned := by rw [inputs];exact c.layout.aligned src
    outputAligned := by rw [out];exact c.layout.aligned dst
    canonical := by
      intro i
      unfold BlsG2Double.inputValue BlsG2Double.inputSlot
      rw [inputs]
      exact left.canonical i

    modulusMatches := tab.modulusMatches
    inverseMatches := tab.inverseMatches
    fetchSuffix := tab.fetchSuffix
  }

#print axioms doubleResources

end Crypto.BlsG2InSubgroup.RISCV64
