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

open Crypto.BlsG2MulNegX.RISCV64 (Input Output source destination point pos neg)
variable {c : Resources base} {a b d : Slot} {q : EthLib.Cryptography.Bls.G2}

theorem signed_included (h : Nested c s .signed) (x : point s = loc c.cpu a)
    (y : pos s = loc c.cpu b) (z : neg s = loc c.cpu d)
    (bp : b ≠ .input) (dp : d ≠ .input) :
    Included (BlsG2MulNegX.RISCV64.scopeAt s) (scopeAt c.cpu) := by
  have input : source s .point = slot c.cpu a := congrArg pointRegion x
  have plus : destination s .pos = slot c.cpu b := congrArg pointRegion y
  have minus : destination s .neg = slot c.cpu d := congrArg pointRegion z
  have grant (i : Output) (p : Addr) (hit : (destination s i).Contains p) :
      (scopeAt c.cpu).exclusive p := by
    cases i with
    | stack => exact .inl (h.inside p hit)
    | pos => exact .inl (c.inStack b bp p (plus ▸ hit))
    | neg => exact .inl (c.inStack d dp p (minus ▸ hit))

  have write (p : Addr) (e : (BlsG2MulNegX.RISCV64.scopeAt s).exclusive p) :
      (scopeAt c.cpu).exclusive p := e.elim (fun i hit => grant i p hit)
  refine ⟨?_,write⟩
  rintro p ((code|⟨i,u⟩)|e)
  · exact .inl (h.shared p (.inl code))
  · by_cases a' : i = .point
    · rw [a',input] at u;exact c.held a p u
    · exact .inl (h.shared p (.inr ⟨i,a',u⟩))
  · exact .inr (write p e)

def signedResources (h : Nested c s .signed) (x : point s = loc c.cpu a)
    (y : pos s = loc c.cpu b) (z : neg s = loc c.cpu d)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) (bp : b ≠ .input) (dp : d ≠ .input)
    (na : a ≠ .result) (nb : b ≠ .result) (nd : d ≠ .result)
    (src : Holds s.mem (loc c.cpu a) q) :
    BlsG2MulNegX.RISCV64.Resources (target c.cpu.pc .signed) := by
  have input : source s .point = slot c.cpu a := congrArg pointRegion x
  have plus : destination s .pos = slot c.cpu b := congrArg pointRegion y
  have minus : destination s .neg = slot c.cpu d := congrArg pointRegion z
  have grant (i : Output) (p : Addr) (hit : (destination s i).Contains p) :
      (scopeAt c.cpu).exclusive p := by
    cases i with
    | stack => exact .inl (h.inside p hit)
    | pos => exact .inl (c.inStack b bp p (plus ▸ hit))
    | neg => exact .inl (c.inStack d dp p (minus ▸ hit))
  have immutable (i : Output) : (destination s i).Disjoint (slot c.cpu a) := by
    cases i with
    | stack => exact h.safe a (fun _ => na)
    | pos => rw [plus];exact c.layout.apart b a ab.symm
    | neg => rw [minus];exact c.layout.apart d a ad.symm
  have tab : BlsG2MulNegX.RISCV64.CofactorTables (target c.cpu.pc .signed) s := h.tables
  exact {
    cpu := s
    pc := h.pc
    stackAligned := h.aligned
    returnAligned := h.link
    sourceValid := by
      intro i
      by_cases hi : i = .point
      · rw [hi,input];exact c.layout.valid a
      · exact tab.constantsValid i hi
    destValid := by
      intro i
      cases i with
      | stack => exact h.valid
      | pos => rw [plus];exact c.layout.valid b
      | neg => rw [minus];exact c.layout.valid d
    disjoint := by
      intro i j ne
      cases i <;> cases j <;> try contradiction
      · rw [plus];exact h.safe b (fun _ => nb)
      · rw [minus];exact h.safe d (fun _ => nd)
      · rw [plus];exact fun p u => h.safe b (fun _ => nb) p u.symm
      · rw [plus,minus];exact c.layout.apart b d bd
      · rw [minus];exact fun p u => h.safe d (fun _ => nd) p u.symm
      · rw [minus,plus];exact c.layout.apart d b bd.symm
    immutable := by
      intro i j
      by_cases hj : j = .point
      · rw [hj,input];exact immutable i
      · exact fun p u => c.separate p (grant i p u.1) (h.shared p (.inr ⟨j,hj,u.2⟩))
    separate := fun i j p u => c.separate p (grant i p u.1) (h.shared p (.inl ⟨j,u.2⟩))
    reads := by
      intro i
      by_cases hi : i = .point
      · rw [hi,input];exact h.readSlot a
      · exact fun p hit => h.readPool p ⟨i,hi,hit⟩
    readDest := by
      intro i
      cases i with
      | stack => exact h.readStack
      | pos => rw [plus];exact h.readSlot b
      | neg => rw [minus];exact h.readSlot d
    writes := fun i p hit => h.writable p (grant i p hit)
    sourceAligned := by rw [x];exact c.layout.aligned a
    posAligned := by rw [y];exact c.layout.aligned b
    negAligned := by rw [z];exact c.layout.aligned d
    canonical := by rw [x];exact src.canonical
    placed := tab.placed
    padding := tab.padding
    codeValid := tab.codeValid
    parameterAligned := tab.parameterAligned
    negBaseAligned := tab.negBaseAligned
    infinityAligned := tab.infinityAligned
    oneAligned := tab.oneAligned
    negPoolAligned := tab.negPoolAligned
    poolAligned := tab.poolAligned
    arithmeticAligned := tab.arithmeticAligned
    parameterMatches := tab.parameterMatches
    negModulus := tab.negModulus
    arithmeticModulus := tab.arithmeticModulus
    literal := tab.literal
    oneMatches := tab.oneMatches
    modulusMatches := tab.modulusMatches
    inverseMatches := tab.inverseMatches
  }

#print axioms signedResources
end Crypto.BlsG2InSubgroup.RISCV64
