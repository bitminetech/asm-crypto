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

theorem add_included (h : Nested c s .add) (x : s.reg 10 = loc c.cpu src)
    (y : s.reg 11 = loc c.cpu other) (z : s.reg 12 = loc c.cpu dst)
    (w : dst ≠ .input) :
    Included (BlsG2Add.RISCV64.scopeAt s) (scopeAt c.cpu) := by
  let input (i : Bool) := if i then other else src
  have inputs (i : Bool) : BlsG2Add.source (BlsG2Add.RISCV64.layout s) i = loc c.cpu (input i) := by
    cases i
    · exact x
    · exact y
  have out : (BlsG2Add.RISCV64.layout s).destination = loc c.cpu dst := z
  have excl (p : Addr) (e : (BlsG2Add.RISCV64.scopeAt s).exclusive p) : (scopeAt c.cpu).exclusive p := by
    rcases e with a|b
    · rw [out] at a;exact .inl (c.inStack dst w p (a))
    · exact .inl (h.inside p b)
  refine ⟨?_,excl⟩
  rintro p (sh|ex)
  · rcases sh with code|arith|one|⟨i,a⟩
    · exact .inl (h.shared p (.inl code))
    · exact .inl (h.shared p (.inr (.inl arith)))
    · exact .inl (h.shared p (.inr (.inr (.inr one))))
    · rw [inputs] at a;exact c.held (input i) p a
  · exact .inr (excl p ex)

def addResources (h : Nested c s .add) (x : s.reg 10 = loc c.cpu src)
    (y : s.reg 11 = loc c.cpu other) (z : s.reg 12 = loc c.cpu dst)
    (ad : src ≠ dst) (bd : other ≠ dst) (w : dst ≠ .input)
    (left : Holds s.mem (loc c.cpu src) q) (right : Holds s.mem (loc c.cpu other) r) :
    BlsG2Add.RISCV64.Caller (target c.cpu.pc .add) := by
  let input (i : Bool) := if i then other else src
  have inputs (i : Bool) : BlsG2Add.source (BlsG2Add.RISCV64.layout s) i = loc c.cpu (input i) := by
    cases i
    · exact x
    · exact y
  have out : (BlsG2Add.RISCV64.layout s).destination = loc c.cpu dst := z
  have tab : BlsG2Add.RISCV64.CofactorTables (target c.cpu.pc .add) s := h.tables
  have sep (i : Bool) : dst ≠ input i := by cases i;exact ad.symm;exact bd.symm
  exact {
    cpu := s
    pc := h.pc
    placed := tab.placed
    sourceValid := fun i => by rw [inputs];exact c.layout.valid (input i)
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
    stackSource := fun i => by rw [inputs];exact h.apart (input i)
    stackOutput := by rw [out];exact h.apart dst
    stackPool := h.publicStack (fun p a => h.shared p (.inr (.inr (.inl a))))
    stackCode := fun i => h.publicStack (fun p a => h.shared p (.inl ⟨i,a⟩))
    outPool := by rw [out];exact h.publicSlot w (fun p a => h.shared p (.inr (.inr (.inl a))))
    outCode := fun i => by rw [out];exact h.publicSlot w (fun p a => h.shared p (.inl ⟨i,a⟩))
    disjoint := fun i => by rw [out,inputs];exact c.layout.apart dst (input i) (sep i)
    readSource := fun i => by rw [inputs];exact h.slotRead (input i)
    readStack := h.stackRead
    readPool := h.poolRead tab.poolValid tab.poolAligned (fun _ a => .inr (.inl a))
    writeStack := h.stackWrite
    writeOutput := by rw [out];exact h.slotWrite w
    stackAligned := h.aligned
    returnAligned := h.link
    sourceAligned := fun i => by rw [inputs];exact c.layout.aligned (input i)
    outputAligned := by rw [out];exact c.layout.aligned dst
    canonical := by
      intro b i
      unfold BlsG2Add.inputValue BlsG2Add.inputSlot
      rw [inputs]
      cases b
      · exact left.canonical i
      · exact right.canonical i
    oneValid := tab.oneValid
    readOne := h.poolRead tab.oneValid tab.oneAligned (fun _ a => .inr (.inr a))
    stackOne := h.publicStack (fun p a => h.shared p (.inr (.inr (.inr a))))
    outOne := by rw [out];exact h.publicSlot w (fun p a => h.shared p (.inr (.inr (.inr a))))
    oneMatches := tab.oneMatches
    modulusMatches := tab.modulusMatches
    inverseMatches := tab.inverseMatches
    fetchSuffix := tab.fetchSuffix
  }

#print axioms addResources

end Crypto.BlsG2InSubgroup.RISCV64
