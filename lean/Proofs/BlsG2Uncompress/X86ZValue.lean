import Proofs.BlsG2Uncompress.X86ZCursor

set_option maxRecDepth 25000
set_option maxHeartbeats 850000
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
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsG1Uncompress.X86_64 (parserAuthority parser_authority_scoped)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)
variable {args trail : List Event} {y : Nat × Nat}

open Crypto.X86_64 (DataByte)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open EthLib.Base.ByteOrder (toLE)
variable {z : Element}

attribute [local irreducible] writeWords

def zStores (mem : Arm64.Memory) (sp source : Val) :=
  writeWords (copyWords mem (sp + 192#64) source 6) (sp + 240#64) (fun _ => 0#64) 6

theorem z_untouched (mem : Arm64.Memory) (sp source : Val) (valid : (pointRegion sp).Valid)
    (p : Val) (outside : ¬(Region.mk (sp + 192#64) 96).Contains p) :
    (zStores mem sp source).cells p = mem.cells p := by
  have low := slice_valid _ 192 48 valid (by change _ ≤ 288; decide) (by decide)
  have high := slice_valid _ 240 48 valid (by change _ ≤ 288; decide) (by decide)
  have shift : (sp + 240#64).toNat = (sp + 192#64).toNat + 48 := by
    change sp.toNat + 288 ≤ 2^64 at valid
    simp only [BitVec.toNat_add]
    change (sp.toNat + 240) % 2^64 = (sp.toNat + 192) % 2^64 + 48
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hi : ¬(Region.mk (sp + 240#64) 48).Contains p := by
    simp only [Region.Contains, shift] at outside ⊢; omega
  have lo : ¬(Region.mk (sp + 192#64) 48).Contains p := by
    simp only [Region.Contains] at outside ⊢; omega
  unfold zStores copyWords
  exact (writeWords_outside (copyWords mem (sp + 192#64) source 6) (sp + 240#64) (fun _ => 0#64)
    6 p (caller_outside_delta _ high p hi)).trans
      (writeWords_outside mem (sp + 192#64) (fun i => mem.read64 (source + BitVec.ofNat 64 (8 * i)))
        6 p (caller_outside_delta _ low p lo))

theorem z_point (mem : Arm64.Memory) (sp source : Val) (valid : (pointRegion sp).Valid)
    (literal : (readWords mem source).bytes = toLE 48 (2 ^ 384 % BlsFpNeg.modulus)) :
    readPoint (zStores mem sp source) sp =
      ⟨(readFp2 mem sp).bytes, (readFp2 mem (sp + 96#64)).bytes, one⟩ := by
  let before := copyWords mem (sp + 192#64) source 6
  have keep (off : Nat) (le : off + 96 ≤ 192) :
      readFp2 (zStores mem sp source) (sp + BitVec.ofNat 64 off) = readFp2 mem (sp + BitVec.ofNat 64 off) := by
    have apart := slices_disjoint _ off 96 192 96 valid le (by change _ ≤ 288; decide) (by decide) (by decide)
    exact Crypto.BlsFp6Neg.fp2_bytes_agree _ _ (slice_valid _ off 96 valid (by change off + 96 ≤ 288; omega) (by decide))
      (fun q inside => z_untouched mem sp source valid q (fun hit => apart q ⟨inside,hit⟩))
  have first := keep 0 (by decide)
  simp only [BitVec.add_zero] at first
  have second := keep 96 (by decide)
  have low : readWords (zStores mem sp source) (sp + 192#64) = readWords mem source := by
    apply Eq.trans _ (Crypto.BlsG1Uncompress.ARM64.copied_field mem (sp + 192#64) source)
    have apart := slices_disjoint _ 192 48 240 48 valid (by decide) (by change _ ≤ 288; decide) (by decide) (by decide)
    apply Crypto.BlsFp12Conjugate.words_agree _ _ (slice_valid _ 192 48 valid (by change _ ≤ 288; decide) (by decide))
    intro p inside
    unfold zStores
    exact writeWords_outside before (sp + 240#64) (fun _ => 0#64) 6 p (caller_outside_delta _
      (slice_valid _ 240 48 valid (by change _ ≤ 288; decide) (by decide)) p (fun hit => apart p ⟨inside, hit⟩))
  have high : (readWords (zStores mem sp source) (sp + 240#64)).bytes = toLE 48 0 := by
    have h := zero_field .finiteZ before (sp + 240#64) 0 (by decide)
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 by rfl, BitVec.add_zero] at h
    change (readWords (writeWords before (sp + 240#64) (fun _ => 0#64) 6) (sp + 240#64)).bytes = _ at h
    exact h
  rw [readPoint, first, second]
  simp only [readFp2, BlsFp2Add.Coefficients.bytes, BitVec.add_assoc,
    show 192#64 + 48#64 = 240#64 by decide, low, high, literal]
  rfl

theorem outside_word (s t : Cpu) (addr : Val) (valid : (Region.mk addr 8).Valid)
    (cells : ∀ p, (Region.mk addr 8).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p) :
    t.mem.readSize .q addr = s.mem.readSize .q addr := by
  apply Mem.readN_congr
  intro i fits
  have equal := cells _ (caller_region_contains_offset _ valid i fits)
  simp only [byteView, Arm64.Memory.ofFn, Option.some.injEq] at equal
  exact congrArg Prod.snd equal

#print axioms z_untouched
#print axioms z_point
#print axioms outside_word

end Crypto.BlsG2Uncompress.X86_64
