import Proofs.Ed25519PublicKey.RISCV64QualifiedEntry
import Proofs.Ed25519Expand.RISCV64Entry
import Proofs.Ed25519PointMul.RISCV64Scope
import Proofs.Ed25519PointEncode.RISCV64Entry

namespace Crypto.Ed25519.PublicKey.RISCV64.Qualified

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_inside)

def expandBase (base : Addr) := base + 880#64
def mulBase (base : Addr) := base + 2752#64
def encodeBase (base : Addr) := base + 3952#64

def wrapperRegion (base : Addr) : Region := ⟨base, 96⟩
def basePointRegion (base : Addr) : Region := ⟨base + 6448#64, 128⟩
def expandText (base : Addr) : Region := ⟨expandBase base, 138⟩
def hashClosure (base : Addr) : Region := ⟨Expand.RISCV64.shaBase (expandBase base), 3032⟩

def seedRegion (s : CPU) : Region := ⟨s.reg 10#5, 32⟩
def outputRegion (s : CPU) : Region := ⟨s.reg 11#5, 32⟩
def rootFrame (s : CPU) := stackRegion (s.reg 2#5) 1664

def encodeShared (base : Addr) (p : Addr) : Prop :=
  (PointEncode.RISCV64.encoderRegion (encodeBase base)).Contains p ∨
  (FePow.RISCV64.entryRegion (PointEncode.RISCV64.powerBase (encodeBase base))).Contains p ∨
  (FePow.RISCV64.multiplierRegion (PointEncode.RISCV64.powerBase (encodeBase base))).Contains p ∨
  (PointEncode.RISCV64.freezeRegion (encodeBase base)).Contains p ∨
  (PointEncode.RISCV64.exponentRegion (encodeBase base)).Contains p

def shared (base : Addr) (s : CPU) (p : Addr) : Prop :=
  (wrapperRegion base).Contains p ∨ (seedRegion s).Contains p ∨ (basePointRegion base).Contains p ∨
  (expandText base).Contains p ∨ (hashClosure base).Contains p ∨
  PointMul.RISCV64.linkedText (mulBase base) p ∨
  (PointMul.RISCV64.coefficientRegion (mulBase base)).Contains p ∨ encodeShared base p

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared := shared base s
  exclusive p := (rootFrame s).Contains p ∨ (outputRegion s).Contains p

def Contained (child parent : BorrowScope) : Prop :=
  (∀ p, child.protected p → parent.protected p) ∧ (∀ p, child.exclusive p → parent.exclusive p)

private theorem sliceInside {s : CPU} (available : 1664 ≤ (s.reg 2#5).toNat)
    {off len : Nat} (fits : off + len ≤ 1664) {p : Addr}
    (inside : (regionSlice (rootFrame s) off len).Contains p) :
    (rootFrame s).Contains p :=
  regionSlice_inside _ _ _ (stackRegion_valid _ _ available) fits p inside

theorem expandIncluded {base s entered} (available : 1664 ≤ (s.reg 2#5).toNat)
    (stack : entered.reg 2#5 = s.reg 2#5 - 304#64)
    (source : entered.reg 10#5 = s.reg 10#5) (result : entered.reg 11#5 = s.reg 2#5 - 304#64) :
    Contained (Expand.RISCV64.memory (expandBase base) entered).scope (scope base s) := by
  let child := Expand.RISCV64.memory (expandBase base) entered
  have seed : child.seed = seedRegion s := by
    change (⟨entered.reg 10#5, 32⟩ : Region) = _
    rw [source]
    rfl
  have frame : child.frame = regionSlice (rootFrame s) 0 1360 := by
    change stackRegion (entered.reg 2#5) 1360 = _
    rw [stack, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
    unfold stackRegion
    rw [BitVec.sub_sub]
    rfl
  have output : child.output = regionSlice (rootFrame s) 1360 64 := by
    change (⟨entered.reg 11#5, 64⟩ : Region) = _
    rw [result, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
  have writes (p : Addr) (h : child.scope.exclusive p) : (rootFrame s).Contains p := by
    change child.output.Contains p ∨ child.frame.Contains p at h
    rw [output, frame] at h
    exact h.elim (sliceInside available (by decide : 1360 + 64 ≤ 1664))
      (sliceInside available (by decide : 0 + 1360 ≤ 1664))
  refine ⟨?_, fun p h => .inl (writes p h)⟩
  intro p h
  rcases h with (h | h | h) | h
  · change child.seed.Contains p at h
    rw [seed] at h
    exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inl (writes p h))

theorem mulIncluded {base s entered} (available : 1664 ≤ (s.reg 2#5).toNat)
    (stack : entered.reg 2#5 = s.reg 2#5 - 304#64)
    (scalar : entered.reg 10#5 = s.reg 2#5 - 304#64)
    (point : entered.reg 11#5 = base + 6448#64)
    (result : entered.reg 12#5 = s.reg 2#5 - 304#64 + 64#64) :
    Contained (PointMul.RISCV64.borrow (mulBase base) entered) (scope base s) := by
  have frame : PointMul.RISCV64.stackRegion entered = regionSlice (rootFrame s) 112 1248 := by
    unfold PointMul.RISCV64.stackRegion
    rw [stack, rootFrame, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
    rfl
  have input : PointMul.RISCV64.inputRegion entered = basePointRegion base := by
    unfold PointMul.RISCV64.inputRegion basePointRegion
    rw [point]
  have scalarSlot : PointMul.RISCV64.scalarRegion entered = regionSlice (rootFrame s) 1360 32 := by
    unfold PointMul.RISCV64.scalarRegion
    rw [scalar, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
  have output : PointMul.RISCV64.outputRegion entered = regionSlice (rootFrame s) 1424 128 := by
    unfold PointMul.RISCV64.outputRegion
    rw [result, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    bv_omega
  have writes (p : Addr) (h : (PointMul.RISCV64.borrow (mulBase base) entered).exclusive p) :
      (rootFrame s).Contains p := by
    change (PointMul.RISCV64.stackRegion entered).Contains p ∨ (PointMul.RISCV64.outputRegion entered).Contains p at h
    rw [frame, output] at h
    exact h.elim (sliceInside available (by decide : 112 + 1248 ≤ 1664))
      (sliceInside available (by decide : 1424 + 128 ≤ 1664))
  refine ⟨?_, fun p h => .inl (writes p h)⟩
  intro p h
  rcases h with (text | coef | scalarHit | inputHit) | written
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl text))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl coef)))))))
  · rw [scalarSlot] at scalarHit
    exact .inr (.inl (sliceInside available (by decide : 1360 + 32 ≤ 1664) scalarHit))
  · rw [input] at inputHit
    exact .inl (.inr (.inr (.inl inputHit)))
  · exact .inr (.inl (writes p written))

theorem encodeIncluded {base s entered} (available : 1664 ≤ (s.reg 2#5).toNat)
    (stack : entered.reg 2#5 = s.reg 2#5 - 304#64)
    (point : entered.reg 10#5 = s.reg 2#5 - 304#64 + 64#64) (result : entered.reg 11#5 = s.reg 11#5) :
    Contained (PointEncode.RISCV64.borrow (encodeBase base) entered) (scope base s) := by
  have frame : PointEncode.RISCV64.stackRegion entered = regionSlice (rootFrame s) 880 480 := by
    unfold PointEncode.RISCV64.stackRegion
    rw [stack, rootFrame, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
    rfl
  have input : PointEncode.RISCV64.inputRegion entered = regionSlice (rootFrame s) 1424 128 := by
    unfold PointEncode.RISCV64.inputRegion
    rw [point, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    bv_omega
  have output : PointEncode.RISCV64.outputRegion entered = outputRegion s := by
    unfold PointEncode.RISCV64.outputRegion outputRegion
    rw [result]
  have writes (p : Addr) (h : (PointEncode.RISCV64.borrow (encodeBase base) entered).exclusive p) :
      (scope base s).exclusive p := by
    change (PointEncode.RISCV64.stackRegion entered).Contains p ∨ (PointEncode.RISCV64.outputRegion entered).Contains p at h
    rw [frame, output] at h
    exact h.imp (sliceInside available (by decide : 880 + 480 ≤ 1664)) id
  refine ⟨?_, writes⟩
  intro p h
  have asShared (child : encodeShared base p) : (scope base s).protected p :=
    .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr child)))))))
  rcases h with (encoder | power | mul | freeze | exponent | pointHit) | out
  · exact asShared (.inl encoder)
  · exact asShared (.inr (.inl power))
  · exact asShared (.inr (.inr (.inl mul)))
  · exact asShared (.inr (.inr (.inr (.inl freeze))))
  · exact asShared (.inr (.inr (.inr (.inr exponent))))
  · rw [input] at pointHit
    exact .inr (.inl (sliceInside available (by decide : 1424 + 128 ≤ 1664) pointHit))
  · exact .inr (writes p out)

end Crypto.Ed25519.PublicKey.RISCV64.Qualified
