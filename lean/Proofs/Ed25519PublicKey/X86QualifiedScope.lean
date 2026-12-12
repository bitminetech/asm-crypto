import Proofs.Ed25519PublicKey.X86QualifiedEntry
import Proofs.Ed25519Expand.X86Entry
import Proofs.Ed25519PointMul.X86Scope
import Proofs.Ed25519PointEncode.X86Entry

namespace Crypto.Ed25519.PublicKey.X86_64.Qualified

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_inside)

abbrev LinkProfile := Expand.X86_64.LinkProfile

def expandBase (base : Val) := base + 1040#64
def mulBase (base : Val) := base + 2640#64
def encodeBase (base : Val) := base + 4688#64

def wrapperRegion (base : Val) : Region := ⟨base, 89⟩
def basePointRegion (base : Val) : Region := ⟨base + 7352#64, 128⟩
def seedRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def callerReturn (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def rootFrame (s : Cpu) := stackRegion (s.regs.get .rsp) 1416

def encodeShared (base : Val) (p : Val) : Prop :=
  (PointEncode.X86_64.encoderRegion (encodeBase base)).Contains p ∨
  (FePow.X86_64.wrapperArea (PointEncode.X86_64.powerBase (encodeBase base))).Contains p ∨
  (FePow.X86_64.multiplierArea (PointEncode.X86_64.powerBase (encodeBase base))).Contains p ∨
  (⟨PointEncode.X86_64.freezeBase (encodeBase base), byteLength Freeze.x86Instructions⟩ : Region).Contains p ∨
  (PointEncode.X86_64.exponentRegion (encodeBase base)).Contains p

def shared (profile : LinkProfile) (base : Val) (s : Cpu) (p : Val) : Prop :=
  (wrapperRegion base).Contains p ∨ (seedRegion s).Contains p ∨ (basePointRegion base).Contains p ∨
  (callerReturn s).Contains p ∨ (Expand.X86_64.rootImage profile (expandBase base)).Contains p ∨
  (Expand.X86_64.shaImage profile (expandBase base)).Contains p ∨
  PointMul.X86_64.textFootprint (mulBase base) p ∨
  (PointMul.X86_64.coefficientRegion (mulBase base)).Contains p ∨ encodeShared base p

def scope (profile : LinkProfile) (base : Val) (s : Cpu) : BorrowScope where
  shared := shared profile base s
  exclusive p := (rootFrame s).Contains p ∨ (outputRegion s).Contains p

def Contained (child parent : BorrowScope) : Prop :=
  (∀ p, child.protected p → parent.protected p) ∧ (∀ p, child.exclusive p → parent.exclusive p)

private theorem sliceInside {s : Cpu} (available : 1416 ≤ (s.regs.get .rsp).toNat)
    {off len : Nat} (fits : off + len ≤ 1416) {p : Val}
    (inside : (regionSlice (rootFrame s) off len).Contains p) :
    (rootFrame s).Contains p :=
  regionSlice_inside _ _ _ (stackRegion_valid _ _ available) fits p inside

theorem expandIncluded {profile base s entered} (available : 1416 ≤ (s.regs.get .rsp).toNat)
    (stack : entered.regs.get .rsp = s.regs.get .rsp - 256#64)
    (source : entered.regs.get .rdi = s.regs.get .rdi) (result : entered.regs.get .rsi = s.regs.get .rsp - 248#64) :
    Contained (Expand.X86_64.rootScope profile (expandBase base) entered) (scope profile base s) := by
  have seed : Expand.X86_64.seedRegion entered = seedRegion s := by
    unfold Expand.X86_64.seedRegion seedRegion
    rw [source]
  have frame : Expand.X86_64.frameRegion entered = regionSlice (rootFrame s) 0 1160 := by
    unfold Expand.X86_64.frameRegion
    rw [stack, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
    unfold stackRegion
    rw [BitVec.sub_sub]
    rfl
  have output : Expand.X86_64.outputRegion entered = regionSlice (rootFrame s) 1168 64 := by
    unfold Expand.X86_64.outputRegion
    rw [result, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
  have link : Expand.X86_64.linkRegion entered = regionSlice (rootFrame s) 1160 8 := by
    unfold Expand.X86_64.linkRegion
    rw [stack, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
  have writes (p : Val) (h : (Expand.X86_64.rootScope profile (expandBase base) entered).exclusive p) :
      (rootFrame s).Contains p := by
    change (Expand.X86_64.outputRegion entered).Contains p ∨ (Expand.X86_64.frameRegion entered).Contains p at h
    rw [output, frame] at h
    exact h.elim (sliceInside available (by decide : 1168 + 64 ≤ 1416))
      (sliceInside available (by decide : 0 + 1160 ≤ 1416))
  refine ⟨?_, fun p h => .inl (writes p h)⟩
  intro p h
  rcases h with (source | returnSlot | root | sha) | written
  · rw [seed] at source
    exact .inl (.inr (.inl source))
  · rw [link] at returnSlot
    exact .inr (.inl (sliceInside available (by decide : 1160 + 8 ≤ 1416) returnSlot))
  · exact .inl (.inr (.inr (.inr (.inr (.inl root)))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl sha))))))
  · exact .inr (.inl (writes p written))

theorem mulIncluded {profile base s entered} (available : 1416 ≤ (s.regs.get .rsp).toNat)
    (stack : entered.regs.get .rsp = s.regs.get .rsp - 256#64)
    (scalar : entered.regs.get .rdi = s.regs.get .rsp - 248#64)
    (point : entered.regs.get .rsi = base + 7352#64)
    (result : entered.regs.get .rdx = s.regs.get .rsp - 248#64 + 64#64) :
    Contained (PointMul.X86_64.borrow (mulBase base) entered) (scope profile base s) := by
  have frame : PointMul.X86_64.stackRegion entered = regionSlice (rootFrame s) 0 1160 := by
    unfold PointMul.X86_64.stackRegion
    rw [stack, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
    rw [BitVec.sub_sub]
    rfl
  have input : PointMul.X86_64.inputRegion entered = basePointRegion base := by
    unfold PointMul.X86_64.inputRegion basePointRegion
    rw [point]
  have scalarSlot : PointMul.X86_64.scalarRegion entered = regionSlice (rootFrame s) 1168 32 := by
    unfold PointMul.X86_64.scalarRegion
    rw [scalar, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
  have link : PointMul.X86_64.returnRegion entered = regionSlice (rootFrame s) 1160 8 := by
    unfold PointMul.X86_64.returnRegion
    rw [stack, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
  have output : PointMul.X86_64.outputRegion entered = regionSlice (rootFrame s) 1232 128 := by
    unfold PointMul.X86_64.outputRegion
    rw [result, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    bv_omega
  have writes (p : Val) (h : (PointMul.X86_64.borrow (mulBase base) entered).exclusive p) :
      (rootFrame s).Contains p := by
    change (PointMul.X86_64.stackRegion entered).Contains p ∨ (PointMul.X86_64.outputRegion entered).Contains p at h
    rw [frame, output] at h
    exact h.elim (sliceInside available (by decide : 0 + 1160 ≤ 1416))
      (sliceInside available (by decide : 1232 + 128 ≤ 1416))
  refine ⟨?_, fun p h => .inl (writes p h)⟩
  intro p h
  rcases h with (text | coef | returnSlot | scalarHit | inputHit) | written
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl text)))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl coef))))))))
  · rw [link] at returnSlot
    exact .inr (.inl (sliceInside available (by decide : 1160 + 8 ≤ 1416) returnSlot))
  · rw [scalarSlot] at scalarHit
    exact .inr (.inl (sliceInside available (by decide : 1168 + 32 ≤ 1416) scalarHit))
  · rw [input] at inputHit
    exact .inl (.inr (.inr (.inl inputHit)))
  · exact .inr (.inl (writes p written))

theorem encodeIncluded {profile base s entered} (available : 1416 ≤ (s.regs.get .rsp).toNat)
    (stack : entered.regs.get .rsp = s.regs.get .rsp - 256#64)
    (point : entered.regs.get .rdi = s.regs.get .rsp - 248#64 + 64#64)
    (result : entered.regs.get .rsi = s.regs.get .rsi) :
    Contained (PointEncode.X86_64.borrow (encodeBase base) entered) (scope profile base s) := by
  have frame : PointEncode.X86_64.stackRegion entered = regionSlice (rootFrame s) 768 392 := by
    unfold PointEncode.X86_64.stackRegion
    rw [stack, rootFrame, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
    rfl
  have link : PointEncode.X86_64.returnRegion entered = regionSlice (rootFrame s) 1160 8 := by
    unfold PointEncode.X86_64.returnRegion
    rw [stack, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
  have input : PointEncode.X86_64.inputRegion entered = regionSlice (rootFrame s) 1232 128 := by
    unfold PointEncode.X86_64.inputRegion
    rw [point, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    bv_omega
  have output : PointEncode.X86_64.outputRegion entered = outputRegion s := by
    unfold PointEncode.X86_64.outputRegion outputRegion
    rw [result]
  have writes (p : Val) (h : (PointEncode.X86_64.borrow (encodeBase base) entered).exclusive p) :
      (scope profile base s).exclusive p := by
    change (PointEncode.X86_64.stackRegion entered).Contains p ∨ (PointEncode.X86_64.outputRegion entered).Contains p at h
    rw [frame, output] at h
    exact h.imp (sliceInside available (by decide : 768 + 392 ≤ 1416)) id
  refine ⟨?_, writes⟩
  intro p h
  have asShared (child : encodeShared base p) : (scope profile base s).protected p :=
    .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr child))))))))
  rcases h with (encoder | power | mul | freeze | exponent | returnSlot | pointHit) | out
  · exact asShared (.inl encoder)
  · exact asShared (.inr (.inl power))
  · exact asShared (.inr (.inr (.inl mul)))
  · exact asShared (.inr (.inr (.inr (.inl freeze))))
  · exact asShared (.inr (.inr (.inr (.inr exponent))))
  · rw [link] at returnSlot
    exact .inr (.inl (sliceInside available (by decide : 1160 + 8 ≤ 1416) returnSlot))
  · rw [input] at pointHit
    exact .inr (.inl (sliceInside available (by decide : 1232 + 128 ≤ 1416) pointHit))
  · exact .inr (writes p out)

end Crypto.Ed25519.PublicKey.X86_64.Qualified
