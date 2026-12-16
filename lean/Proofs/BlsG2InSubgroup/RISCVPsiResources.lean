import Proofs.BlsG2InSubgroup.RISCVGrants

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

variable {c : Resources base} {src dst : Slot} {q : EthLib.Cryptography.Bls.G2}

theorem psi_canonical {m : Arm64.Memory} {p : Addr} (h : Holds m p q) :
    BlsG2Neg.Valid (BlsPsi2.readPoint m p) := by
  rw [Crypto.BlsClearCofactor.read_point]
  exact BlsG2Double.input_canonical ⟨p,p,p,pointRegion p⟩ m h.canonical

theorem Resources.window (c : Resources base) (i : Slot) : BlsFpPow.RISCV64.Window (slot c.cpu i) :=
  ⟨c.layout.valid i,c.layout.aligned i,c.slotRAM i⟩

theorem Resources.held (c : Resources base) (i : Slot) (p : Addr) (a : (slot c.cpu i).Contains p) :
    (scopeAt c.cpu).protected p := by
  by_cases x : i = .input
  · subst i; exact .inl (.inr (.inr a))
  · exact .inr (.inl (c.inStack i x p a))

theorem reverse {r t : Region} (h : r.Disjoint t) : t.Disjoint r :=
  fun p a => h p ⟨a.2,a.1⟩

theorem psi_included (h : Nested c s .psi) (x : s.reg 10 = loc c.cpu src)
    (y : s.reg 11 = loc c.cpu dst) (ne : src ≠ dst) (w : dst ≠ .input) :
    Included (BlsPsi.RISCV64.scope (target c.cpu.pc .psi) s) (scopeAt c.cpu) := by
  have pt : BlsPsi.RISCV64.pointArea s = slot c.cpu src := congrArg pointRegion x
  have out : BlsPsi.RISCV64.resultArea s = slot c.cpu dst := congrArg pointRegion y
  have write (p : Addr) (hit : (BlsPsi.RISCV64.scope (target c.cpu.pc .psi) s).exclusive p) :
      (scopeAt c.cpu).exclusive p := by
    rcases hit with dest|sp
    · exact .inl (c.inStack _ w p (out ▸ dest))
    · exact .inl (h.inside p sp)
  refine ⟨?_,write⟩
  rintro p (hit|ex)
  · rcases hit with code|pool|a
    · exact .inl (h.shared p (.inl code))
    · exact .inl (h.shared p (.inr pool))
    · exact c.held src p (pt ▸ a)
  · exact .inr (write p ex)

def psiResources (h : Nested c s .psi) (x : s.reg 10 = loc c.cpu src)
    (y : s.reg 11 = loc c.cpu dst) (ne : src ≠ dst) (w : dst ≠ .input)
    (arg : Holds s.mem (loc c.cpu src) q) : BlsPsi.RISCV64.Caller (target c.cpu.pc .psi) := by
  have pt : BlsPsi.RISCV64.pointArea s = slot c.cpu src := congrArg pointRegion x
  have out : BlsPsi.RISCV64.resultArea s = slot c.cpu dst := congrArg pointRegion y
  have sub := psi_included h x y ne w
  have tab : BlsPsi.RISCV64.CofactorTables (target c.cpu.pc .psi) s := h.tables
  exact {
    cpu := s
    pc := h.pc
    returnAligned := h.link
    stackAligned := h.aligned
    stackAvailable := h.available
    stackRAM := h.ram
    point := by rw [pt]; exact c.window src
    pointStack := by rw [pt]; exact reverse (h.apart src)
    result := by rw [out]; exact c.window dst
    resultStack := by rw [out]; exact reverse (h.apart dst)
    resultPoint := by rw [out,pt]; exact c.layout.apart dst src ne.symm
    writeResult := by rw [out];exact h.writeSlot w
    readPoint := by rw [pt];exact h.readSlot src
    readStack := h.readStack
    writeStack := h.writeStack
    readConstants := h.readPool
    canonical := by rw [pt];exact psi_canonical arg
    separated := by
      intro p exc sh
      have a := c.separate p (sub.exclusiveAt p exc)
      rcases sh with code|pool|b
      · exact a (h.shared p (.inl code))
      · exact a (h.shared p (.inr pool))
      · rw [pt] at b
        rcases exc with d|sp
        · rw [out] at d;exact c.layout.apart dst src ne.symm p ⟨d,b⟩
        · exact h.apart src (by decide) p ⟨sp,b⟩
    mapped := tab.mapped
    multipliersInput := tab.multipliersInput
    oneInput := tab.oneInput
    xMultiplierValue := tab.xMultiplierValue
    yMultiplierValue := tab.yMultiplierValue
    oneValue := tab.oneValue
    mulPoolWindow := tab.mulPoolWindow
    mulModulus := tab.mulModulus
    mulInverse := tab.mulInverse
    negatePoolWindow := tab.negatePoolWindow
    negateModulus := tab.negateModulus
    exponent := tab.exponent
    affinePool := tab.affinePool
    affineOne := tab.affineOne
    exponentMatch := tab.exponentMatch
    affineOneMatch := tab.affineOneMatch
    affinePoolMatch := tab.affinePoolMatch
    affineInverseMatch := tab.affineInverseMatch
    inverseAdd := tab.inverseAdd
    inverseNegate := tab.inverseNegate
    inverseAddMatch := tab.inverseAddMatch
    inverseNegateMatch := tab.inverseNegateMatch
    multiplyPoolWindow := tab.multiplyPoolWindow
    multiplyModulus := tab.multiplyModulus
    multiplyInverse := tab.multiplyInverse
    squarePoolWindow := tab.squarePoolWindow
    squareModulus := tab.squareModulus
    squareInverse := tab.squareInverse
    fetchSuffix := tab.fetchSuffix
  }


theorem psi2_included (h : Nested c s .psi2) (x : s.reg 10 = loc c.cpu src)
    (w : src ≠ .input) :
    Included (BlsPsi2.RISCV64.scope (target c.cpu.pc .psi2) s) (scopeAt c.cpu) := by
  have pt : BlsPsi2.RISCV64.pointArea s = slot c.cpu src := congrArg pointRegion x

  have write (p : Addr) (hit : (BlsPsi2.RISCV64.scope (target c.cpu.pc .psi2) s).exclusive p) :
      (scopeAt c.cpu).exclusive p := by
    rcases hit with dest|sp
    · exact .inl (c.inStack _ w p (pt ▸ dest))
    · exact .inl (h.inside p sp)
  refine ⟨?_,write⟩
  rintro p (hit|ex)
  · exact .inl (h.shared p hit)
  · exact .inr (write p ex)

def psi2Resources (h : Nested c s .psi2) (x : s.reg 10 = loc c.cpu src)
    (w : src ≠ .input)
    (arg : Holds s.mem (loc c.cpu src) q) : BlsPsi2.RISCV64.Caller (target c.cpu.pc .psi2) := by
  have pt : BlsPsi2.RISCV64.pointArea s = slot c.cpu src := congrArg pointRegion x

  have sub := psi2_included h x w
  have tab : BlsPsi2.RISCV64.CofactorTables (target c.cpu.pc .psi2) s := h.tables
  exact {
    cpu := s
    pc := h.pc
    returnAligned := h.link
    stackAligned := h.aligned
    stackAvailable := h.available
    stackRAM := h.ram
    point := by rw [pt]; exact c.window src
    pointStack := by rw [pt]; exact reverse (h.apart src)
    writePoint := by rw [pt];exact h.writeSlot w
    readPoint := by rw [pt];exact h.readSlot src
    readStack := h.readStack
    writeStack := h.writeStack
    readConstants := h.readPool
    canonical := by rw [pt];exact psi_canonical arg
    separated := by
      intro p exc sh
      have a := c.separate p (sub.exclusiveAt p exc)
      exact a (h.shared p sh)
    mapped := tab.mapped
    scalarInput := tab.scalarInput
    oneInput := tab.oneInput
    scalarValue := tab.scalarValue
    oneValue := tab.oneValue
    scalePoolWindow := tab.scalePoolWindow
    scaleModulus := tab.scaleModulus
    scaleInverse := tab.scaleInverse
    negatePoolWindow := tab.negatePoolWindow
    negateModulus := tab.negateModulus
    exponent := tab.exponent
    affinePool := tab.affinePool
    affineOne := tab.affineOne
    exponentMatch := tab.exponentMatch
    affineOneMatch := tab.affineOneMatch
    affinePoolMatch := tab.affinePoolMatch
    affineInverseMatch := tab.affineInverseMatch
    inverseAdd := tab.inverseAdd
    inverseNegate := tab.inverseNegate
    inverseAddMatch := tab.inverseAddMatch
    inverseNegateMatch := tab.inverseNegateMatch
    multiplyPoolWindow := tab.multiplyPoolWindow
    multiplyModulus := tab.multiplyModulus
    multiplyInverse := tab.multiplyInverse
    squarePoolWindow := tab.squarePoolWindow
    squareModulus := tab.squareModulus
    squareInverse := tab.squareInverse
    fetchSuffix := tab.fetchSuffix
  }

#print axioms psiResources
#print axioms psi2Resources
end Crypto.BlsG2InSubgroup.RISCV64
