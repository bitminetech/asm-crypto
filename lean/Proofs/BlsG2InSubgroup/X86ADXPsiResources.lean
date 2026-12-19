import Proofs.BlsG2InSubgroup.X86Grants

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2InSubgroup.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsG2InSubgroupImage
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

variable {src dst : Slot} {q : EthLib.Cryptography.Bls.G2}
private theorem psi_canonical {m : Arm64.Memory} {p : Val} (h : Holds m p q) :
    BlsG2Neg.Valid (BlsPsi2.readPoint m p) := by
  rw [Crypto.BlsClearCofactor.read_point]
  exact BlsG2Double.input_canonical ⟨p,p,p,pointRegion p⟩ m h.canonical

theorem psiADX_included (mode : hasADX = true) (h : Nested c s .psi) (x : s.regs.get .rdi = loc c.cpu src)
    (y : s.regs.get .rsi = loc c.cpu dst) (ne : src ≠ dst) (w : dst ≠ .input) :
    Included (BlsPsi.X86_64.ADX.scope (target base .psi) s) (scopeAt base c.cpu) := by
  have shared (p : Val) (a : BlsPsi.X86_64.ADX.subgroupStatic (target base .psi) s p) :
      (scopeAt base c.cpu).shared p := by
    apply h.shared p
    simp only [subgroupStatic,mode,ite_true,Bool.false_eq_true,ite_false]
    exact a
  have pt : BlsPsi.X86_64.ADX.pointArea s = slot c.cpu src := congrArg pointRegion x
  have out : BlsPsi.X86_64.ADX.resultArea s = slot c.cpu dst := congrArg pointRegion y
  have write (p : Val) (hit : (BlsPsi.X86_64.ADX.scope (target base .psi) s).exclusive p) :
      (scopeAt base c.cpu).exclusive p := by
    rcases hit with dest|sp
    · exact c.workGrant w (out ▸ dest)
    · exact .inl (h.inside p sp)
  refine ⟨?_,write⟩
  rintro p (hit|ex)
  · rcases hit with code|pool|inc|a
    · exact .inl (shared p (.inl code))
    · exact .inl (shared p (.inr pool))
    · exact .inr (.inl (h.linkInside p inc))
    · exact c.held src p (pt ▸ a)
  · exact .inr (write p ex)

def psiADXResources (mode : hasADX = true) (h : Nested c s .psi) (x : s.regs.get .rdi = loc c.cpu src)
    (y : s.regs.get .rsi = loc c.cpu dst) (ne : src ≠ dst) (w : dst ≠ .input)
    (arg : Holds (byteView s.mem) (loc c.cpu src) q) : BlsPsi.X86_64.ADX.Caller (target base .psi) := by
  have shared (p : Val) (a : BlsPsi.X86_64.ADX.subgroupStatic (target base .psi) s p) :
      (scopeAt base c.cpu).shared p := by
    apply h.shared p
    simp only [subgroupStatic,mode,ite_true,Bool.false_eq_true,ite_false]
    exact a
  have pt : BlsPsi.X86_64.ADX.pointArea s = slot c.cpu src := congrArg pointRegion x
  have out : BlsPsi.X86_64.ADX.resultArea s = slot c.cpu dst := congrArg pointRegion y
  have sub := psiADX_included mode h x y ne w
  have tab : BlsPsi.X86_64.ADX.SubgroupTables (target base .psi) s c.authority := by
    have tab := h.tables
    simp only [Tables,mode,ite_true,Bool.false_eq_true,ite_false] at tab
    exact tab
  exact {
    cpu := s
    live := h.live
    authority := c.authority
    pc := h.pc
    returnCanonical := h.canonicalLink
    stackAligned := h.aligned
    stackAvailable := h.available
    incomingValid := h.linkValid
    readIncoming := h.readLink
    pointValid := by rw [pt]; exact c.layout.valid src
    pointAligned := by rw [pt]; exact c.layout.aligned src
    pointStack := by rw [pt]; exact reverse (h.apart src)
    resultValid := by rw [out]; exact c.layout.valid dst
    resultAligned := by rw [out]; exact c.layout.aligned dst
    resultStack := by rw [out]; exact reverse (h.apart dst)
    resultPoint := by rw [out,pt]; exact c.layout.apart dst src ne.symm
    writeResult := by rw [out];exact h.writeSlot w
    readPoint := by rw [pt];exact c.reads src
    readStack := h.readStack
    writeStack := h.writeStack
    canonicalPoint := by rw [pt];exact psi_canonical arg
    separated := by
      intro p exc sh
      have a := c.separate p (sub.owned p exc)
      rcases sh with code|pool|inc|b
      · exact a (shared p (.inl code))
      · exact a (shared p (.inr pool))
      · rcases exc with d|sp
        · rw [out] at d;exact h.slotLink dst p ⟨d,inc⟩
        · exact h.linkStack p ⟨sp,inc⟩
      · rw [pt] at b
        rcases exc with d|sp
        · rw [out] at d;exact c.layout.apart dst src ne.symm p ⟨d,b⟩
        · exact h.apart src p ⟨sp,b⟩
    loaded := tab.loaded
    executeCode := tab.executeCode
    valid := tab.valid
    targets := tab.targets
    links := tab.links
    readConstants := tab.readConstants
    multipliersValid := tab.multipliersValid
    multipliersAligned := tab.multipliersAligned
    oneValid := tab.oneValid
    xMultiplierValue := tab.xMultiplierValue
    yMultiplierValue := tab.yMultiplierValue
    oneValue := tab.oneValue
    mulPoolValid := tab.mulPoolValid
    mulModulus := tab.mulModulus
    mulInverse := tab.mulInverse
    negatePoolValid := tab.negatePoolValid
    negateModulus := tab.negateModulus
    exponentValid := tab.exponentValid
    exponentAligned := tab.exponentAligned
    affineOneValid := tab.affineOneValid
    affinePoolValid := tab.affinePoolValid
    affinePoolAligned := tab.affinePoolAligned
    exponentMatch := tab.exponentMatch
    affineOneMatch := tab.affineOneMatch
    affinePoolMatch := tab.affinePoolMatch
    affineInverseMatch := tab.affineInverseMatch
    inverseAddValid := tab.inverseAddValid
    inverseNegateValid := tab.inverseNegateValid
    inverseAddMatch := tab.inverseAddMatch
    inverseNegateMatch := tab.inverseNegateMatch
    multiplyPoolValid := tab.multiplyPoolValid
    multiplyModulus := tab.multiplyModulus
    multiplyInverse := tab.multiplyInverse
    squarePoolValid := tab.squarePoolValid
    squareModulus := tab.squareModulus
    squareInverse := tab.squareInverse
  }

#print axioms psiADXResources
end Crypto.BlsG2InSubgroup.X86_64
