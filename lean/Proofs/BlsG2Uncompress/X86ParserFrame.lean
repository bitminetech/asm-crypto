import Proofs.BlsG2Uncompress.X86ParserStep

set_option maxRecDepth 25000
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpCanonical.X86_64 (stack wideStack)

variable {high : Bool} {u v : Cpu} {ev : List Event}


structure WorkBounds (s : Cpu) : Prop where
  lower : 176 ≤ (s.regs.get .rsp).toNat
  upper : (s.regs.get .rsp).toNat + 408 ≤ 2^64

theorem WorkBounds.add (h : WorkBounds s) (n : Nat) (le : n < 408) :
    (s.regs.get .rsp + BitVec.ofNat 64 n).toNat = (s.regs.get .rsp).toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  exact Nat.mod_eq_of_lt (by have := h.upper; omega)

theorem Parsed.keeps_words (h : Parsed base high a s t) (room : WorkBounds a)
    (off : Nat) (fits : off + 48 ≤ 408)
    (disjoint : (if high then 48 else 0) + 48 ≤ off) :
    readWords (byteView t.mem) (a.regs.get .rsp + BitVec.ofNat 64 off) =
    readWords (byteView s.mem) (a.regs.get .rsp + BitVec.ofNat 64 off) := by
  have add := room.add off (by omega)
  have sub : (a.regs.get .rsp - 176#64).toNat = (a.regs.get .rsp).toNat - 176 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact room.lower)
  have dst : (parseDestination high a).toNat = (a.regs.get .rsp).toNat + (if high then 48 else 0) := by
    cases high
    · exact room.add 0 (by decide)
    · exact room.add 48 (by decide)
  apply Crypto.BlsFp12Conjugate.words_agree _ _
  · change (a.regs.get .rsp + BitVec.ofNat 64 off).toNat + 48 ≤ 2^64
    have := room.upper
    omega
  · intro p inside
    change (a.regs.get .rsp + BitVec.ofNat 64 off).toNat ≤ p.toNat ∧ _ at inside
    have stk : ¬(Region.mk (a.regs.get .rsp - 176#64) 168).Contains p := by
      have := room.lower
      simp only [Region.Contains, sub]; omega
    have out : ¬(Region.mk (parseDestination high a) 48).Contains p := by
      simp only [Region.Contains, dst]; omega
    simp only [byteView, Arm64.Memory.ofFn]
    rw [h.frame p stk out]

theorem Parsed.next_input (h : Parsed base true a s t) (room : WorkBounds a)
    (initial : HighEntry fast base a s) :
    (readWords (byteView t.mem) (t.regs.get .rsp + 336#64)).bytes = lowBytes (inputBytes a) := by
  rw [h.stack, h.keeps_words room 336 (by decide) (by decide)]
  exact initial.low

theorem Parsed.low_entry (h : Parsed base true a s t) (room : WorkBounds a)
    (initial : HighEntry fast base a s) (e : Entered fast base .parseLow t u)
    {hi : FieldElement} (ok : coefficient true a = some hi) :
    ParserEntry fast base false a u ∧ (readWords (byteView u.mem) (a.regs.get .rsp + 48#64)).bytes = hi := by
  refine ⟨ParserEntry.low h e (h.next_input room initial), ?_⟩
  have eq := e.words 48 (by decide)
  rw [h.stack] at eq
  rw [eq]
  exact h.value _ ok

theorem Parsed.both (h : Parsed base false a s t) (room : WorkBounds a) {hi lo : FieldElement}
    (prior : (readWords (byteView s.mem) (a.regs.get .rsp + 48#64)).bytes = hi)
    (ok : coefficient false a = some lo) :
    (readFp2 (byteView t.mem) (a.regs.get .rsp)).bytes = ⟨lo, hi⟩ := by
  have first : (readWords (byteView t.mem) (a.regs.get .rsp)).bytes = lo := by
    simpa only [parseDestination, Bool.false_eq_true, if_false, BitVec.add_zero] using h.value _ ok
  have last := (congrArg (·.bytes) (h.keeps_words room 48 (by decide) (by decide))).trans prior
  exact congrArg₂ Crypto.BlsFp2Add.Element.mk first last

#print axioms WorkBounds.add
#print axioms Parsed.keeps_words
#print axioms Parsed.next_input
#print axioms Parsed.low_entry
#print axioms Parsed.both

end Crypto.BlsG2Uncompress.X86_64
