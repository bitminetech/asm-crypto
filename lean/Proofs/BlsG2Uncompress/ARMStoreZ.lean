import Proofs.BlsG2Uncompress.ARMThroughSign
import Proofs.BlsG2Uncompress.ARMInfinityZero
import Proofs.BlsG2Uncompress.ARMEmit

set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice)
open EthLib.Base.ByteOrder (toLE toLE_ofLE)

variable {base : Address} {s : State} {x : Element} {y : Nat × Nat}

def zLow (s : State) := regionSlice (frame s) 1520 48
def zHigh (s : State) := regionSlice (frame s) 1568 48

theorem z_high_base (s : State) : (zHigh s).base = workingStack s + 240#64 := by
  rw [zHigh, frame, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  unfold workingStack
  bv_omega

def zEvents (base sp : Address) :=
  copyOneEvents (base + 0x1e4#64) sp (literalArea base .one).base (sp + 192#64) ++
    zeroEvents (base + 0x208#64) sp (sp + 240#64) 3

structure ZStored (base : Address) (origin before out : State) : Prop where
  cursor : Cursor base origin out 0x218
  context : Context base origin out
  z : (readFp2 out.mem (zArea origin).base).bytes = one
  keep : ∀ p, ¬(zLow origin).Contains p → ¬(zHigh origin).Contains p →
    out.mem.cells p = before.mem.cells p

theorem store_z (c : Invocation base) (cur : Cursor base c.cpu s 0x1e4) (ctx : Context base c.cpu s) :
    ∃ out, LinkedExecution (imageAt base) s (zEvents base (workingStack c.cpu)) out ∧
      ZStored base c.cpu s out := by
  have loc : OneSite.dest .finiteZ s = workingStack c.cpu + 192#64 := by
    change s.sp + 192#64 = _
    rw [cur.stack]
  have dest : copiedRegion (OneSite.dest .finiteZ s) 6 = zLow c.cpu := by
    change (⟨OneSite.dest .finiteZ s, 48⟩ : Region) = ⟨(zArea c.cpu).base, 48⟩
    rw [loc, z_base]
  have sep : (zLow c.cpu).Disjoint (literalArea base .one) := fun p ⟨a,b⟩ =>
    c.separated p (.inr (local_inside c 1520 48 (by decide) a)) (.inr (.inr ⟨.one, b⟩))
  obtain ⟨u, first, lo⟩ := store_one_traced c .finiteZ cur ctx (zLow c.cpu) dest
    (local_valid c 1520 48 (by decide)) sep
    (fun p h => ctx.write p (c.writeFrame p (local_inside c 1520 48 (by decide) h)))
  have after := ctx.advance first
    (fun p h => lo.frame p (fun hit => c.separated p (.inr (local_inside c 1520 48 (by decide) hit)) (.inl h)))
    (fun p ⟨k,h⟩ => lo.frame p (fun hit => c.separated p (.inr (local_inside c 1520 48 (by decide) hit))
      (.inr (.inr ⟨k,h⟩))))
  have pos : ZeroSite.finiteZ.dest (u.readReg64 .x20) u.sp = (zHigh c.cpu).base := by
    change u.sp + 240#64 = _
    rw [lo.cursor.stack, z_high_base]
  obtain ⟨v, second, hi⟩ := zero_traced c .finiteZ lo.cursor after (zHigh c.cpu) pos rfl
    (local_valid c 1568 48 (by decide))
    (fun p h => after.write p (c.writeFrame p (local_inside c 1568 48 (by decide) h)))
  have finish := after.advance second
    (fun p h => hi.frame p (fun hit => c.separated p (.inr (local_inside c 1568 48 (by decide) hit)) (.inl h)))
    (fun p ⟨k,h⟩ => hi.frame p (fun hit => c.separated p (.inr (local_inside c 1568 48 (by decide) hit))
      (.inr (.inr ⟨k,h⟩))))
  have path := first.append second
  rw [cur.pc, cur.stack, loc, lo.cursor.pc, lo.cursor.stack, z_high_base] at path
  refine ⟨v, path, ⟨hi.cursor, finish, ?_, fun p a b => (hi.frame p b).trans (lo.frame p a)⟩⟩
  have kept := words_of_same_cells (zLow c.cpu) (local_valid c 1520 48 (by decide)) (Nat.le_refl 48)
    (fun p h => hi.frame p (fun z => local_disjoint c 1520 48 1568 48 (by decide) (by decide) p ⟨h,z⟩))
  have low : (readWords v.mem (zLow c.cpu).base).bytes = toLE 48 (2 ^ 384 % BlsFpNeg.modulus) := by
    rw [kept, ← toLE_ofLE (readWords u.mem (zLow c.cpu).base).bytes, ofLE_words, lo.value]
  have high : (readWords v.mem (zHigh c.cpu).base).bytes = toLE 48 0 := by
    rw [hi.memory]
    simpa using zero_field .finiteZ u.mem (zHigh c.cpu).base 0 (by decide)
  have address : (zArea c.cpu).base + 48#64 = (zHigh c.cpu).base := by
    rw [z_base, z_high_base, BitVec.add_assoc]
    rfl
  unfold readFp2 BlsFp2Add.Coefficients.bytes
  rw [address]
  exact congrArg₂ Element.mk low high

#print axioms z_high_base
#print axioms store_z

end Crypto.BlsG2Uncompress.ARM64
