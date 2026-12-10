import Proofs.BlsG1Add.X86ADXLeafWindows

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.BlsG1Add.X86_64
open Crypto.X86_64 (byteView byteView_read64 Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem words_view (s : Cpu) (p : Val) : memoryWords s p = readWords (byteView s.mem) p := by
  simp only [memoryWords, readWords, byteView_read64]

structure Pool (base : Val) (s : Cpu) : Prop where
  modulus : ∀ op, memoryWords s (poolRegion base op).base = modulusWords
  inverse : s.mem.readSize .q ((poolRegion base .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem initial_pool {base : Val} (c : Invocation base) : Pool base c.cpu :=
  ⟨fun op => (words_view _ _).trans (c.modulusMatches op),c.inverseMatches⟩

theorem pool_kept {base : Val} (c : Invocation base) {s t : Cpu} {trace : List Event}
    (walk : LinkedReplay (family base) c.authority s trace t) (initial : Pool base s) : Pool base t := by
  have pointwise (op : Operation) (p : Val) (h : (poolRegion base op).Contains p) :
      (byteView t.mem).cells p = (byteView s.mem).cells p := by
    have equal : t.mem.read p = s.mem.read p := by
      apply walk.keeps_unwritable
      intro w
      rcases c.scopeAuthority.write p w with dest | stack
      · exact c.outPool op p ⟨dest,h⟩
      · exact c.stackPool op p ⟨stack,h⟩
    simp only [byteView, Arm64.Memory.ofFn, equal]
  constructor
  · intro op
    rw [words_view, ← initial.modulus op, words_view]
    have valid : (fieldRegion (poolRegion base op).base).Valid := by
      have h := c.poolValid op
      cases op <;> simp only [poolRegion, Region.Valid, fieldRegion] at h ⊢ <;> omega
    apply read_field_agree _ valid
    intro p inside
    apply pointwise op
    change (poolRegion base op).base.toNat ≤ p.toNat ∧ p.toNat < (poolRegion base op).base.toNat+48 at inside
    cases op <;> change _ ≤ p.toNat ∧ p.toNat < _ <;>
      simp only [poolRegion] at inside ⊢ <;> omega
  · rw [byteView_read64, ← initial.inverse,byteView_read64]
    apply read64_eq_of_cells
    intro (j : Fin 8)
    apply pointwise .mul
    rw [show 48#64 = BitVec.ofNat 64 48 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.poolValid .mul) _ (by change (48 : Nat) + j.val < 56; have := j.isLt; omega)

end Crypto.BlsG1Add.Standard.X86_64.ADX
