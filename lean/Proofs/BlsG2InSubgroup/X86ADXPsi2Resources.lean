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

theorem psi2ADX_included (mode : hasADX = true) (h : Nested c s .psi2) (x : s.regs.get .rdi = loc c.cpu src)
    (w : src ≠ .input) :
    Included (BlsPsi2.X86_64.ADX.scope (target base .psi2) s) (scopeAt base c.cpu) := by
  have shared (p : Val) (a : BlsPsi2.X86_64.ADX.subgroupStatic (target base .psi2) s p) :
      (scopeAt base c.cpu).shared p := by
    apply h.shared p
    simp only [subgroupStatic,mode,ite_true,Bool.false_eq_true,ite_false]
    exact a
  have pt : BlsPsi2.X86_64.ADX.pointArea s = slot c.cpu src := congrArg pointRegion x

  have write (p : Val) (hit : (BlsPsi2.X86_64.ADX.scope (target base .psi2) s).exclusive p) :
      (scopeAt base c.cpu).exclusive p := by
    rcases hit with dest|sp
    · exact c.workGrant w (pt ▸ dest)
    · exact .inl (h.inside p sp)
  refine ⟨?_,write⟩
  rintro p (hit|ex)
  · rcases hit with code|pool|inc
    · exact .inl (shared p (.inl code))
    · exact .inl (shared p (.inr pool))
    · exact .inr (.inl (h.linkInside p inc))
  · exact .inr (write p ex)

def psi2ADXResources (mode : hasADX = true) (h : Nested c s .psi2) (x : s.regs.get .rdi = loc c.cpu src)
    (w : src ≠ .input)
    (arg : Holds (byteView s.mem) (loc c.cpu src) q) : BlsPsi2.X86_64.ADX.Caller (target base .psi2) := by
  have shared (p : Val) (a : BlsPsi2.X86_64.ADX.subgroupStatic (target base .psi2) s p) :
      (scopeAt base c.cpu).shared p := by
    apply h.shared p
    simp only [subgroupStatic,mode,ite_true,Bool.false_eq_true,ite_false]
    exact a
  have pt : BlsPsi2.X86_64.ADX.pointArea s = slot c.cpu src := congrArg pointRegion x

  have sub := psi2ADX_included mode h x w
  have tab : BlsPsi2.X86_64.ADX.CofactorTables (target base .psi2) s c.authority := by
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
    writePoint := by rw [pt];exact h.writeSlot w
    readPoint := by rw [pt];exact c.reads src
    readStack := h.readStack
    writeStack := h.writeStack
    canonicalPoint := by rw [pt];exact psi_canonical arg
    separated := by
      intro p exc sh
      have a := c.separate p (sub.owned p exc)
      rcases sh with code|pool|inc
      · exact a (shared p (.inl code))
      · exact a (shared p (.inr pool))
      · rcases exc with d|sp
        · rw [pt] at d;exact h.slotLink src p ⟨d,inc⟩
        · exact h.linkStack p ⟨sp,inc⟩
    loaded := tab.loaded
    executeCode := tab.executeCode
    valid := tab.valid
    targets := tab.targets
    links := tab.links
    readConstants := tab.readConstants
    scalarValid := tab.scalarValid
    scalarAligned := tab.scalarAligned
    oneValid := tab.oneValid
    scalarValue := tab.scalarValue
    oneValue := tab.oneValue
    scalePoolAligned := tab.scalePoolAligned
    scalePoolValid := tab.scalePoolValid
    scaleModulus := tab.scaleModulus
    scaleInverse := tab.scaleInverse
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

#print axioms psi2ADXResources
end Crypto.BlsG2InSubgroup.X86_64
