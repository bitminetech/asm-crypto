import Proofs.BlsFp2SignBit.X86StandardComponentRun

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)

variable {base : Val} {parent : Invocation base} {actual : Cpu} {seen : List Event}

def StableRegion (c : Invocation base) (r : Region) := ∀ p, r.Contains p → ¬c.authority.writable p

theorem Invocation.input_readonly (c : Invocation base) : StableRegion c (inputRegion c.cpu) := by
  intro p input write
  rcases c.permissions.write p write with own | out
  · exact c.stackInput p ⟨regionSlice_inside _ _ _ c.stackValid (by change 344 ≤ 352; decide) p own, input⟩
  · exact c.outputInput p ⟨out, input⟩

theorem Invocation.pool_readonly (c : Invocation base) : StableRegion c (constantPool base) := by
  intro p pool write
  rcases c.permissions.write p write with own | out
  · exact c.stackConstants p ⟨regionSlice_inside _ _ _ c.stackValid (by change 344 ≤ 352; decide) p own, pool⟩
  · exact c.outputConstants p ⟨out, pool⟩

theorem Invocation.child_pool_readonly (c : Invocation base) : StableRegion c (childPool base) := by
  intro p pool write
  rcases c.permissions.write p write with own | out
  · exact c.stackChildConstants p ⟨regionSlice_inside _ _ _ c.stackValid (by change 344 ≤ 352; decide) p own, pool⟩
  · exact c.outputChildConstants p ⟨out, pool⟩

theorem stable_word (path : LinkedReplay (family base) parent.authority parent.cpu seen actual)
    (r : Region) (valid : r.Valid) (stable : StableRegion parent r) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    actual.mem.readSize .q (r.base + BitVec.ofNat 64 off) =
      parent.cpu.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro j inside
  apply path.keeps_unwritable
  apply stable
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by omega)

theorem stable_limbs (path : LinkedReplay (family base) parent.authority parent.cpu seen actual)
    (r : Region) (valid : r.Valid) (stable : StableRegion parent r) (fits : 48 ≤ r.bytes) :
    readLimbs actual.mem r.base = readLimbs parent.cpu.mem r.base := by
  have at0 := stable_word path r valid stable 0 (by omega)
  simp only [BitVec.add_zero] at at0
  unfold readLimbs
  rw [at0, stable_word path r valid stable 8 (by omega), stable_word path r valid stable 16 (by omega),
    stable_word path r valid stable 24 (by omega), stable_word path r valid stable 32 (by omega),
    stable_word path r valid stable 40 (by omega)]

structure CallRegisters (parent : Invocation base) (upper : Bool) (actual : Cpu) : Prop where
  pc : actual.rip = signBase base
  live : actual.ms = none
  sp : stack actual = stack parent.cpu - 64#64
  input : actual.regs.get .rdi = (coefficient parent.cpu upper).base
  output : actual.regs.get .rsi = (localSign parent.cpu).base
  target : canonical (actual.mem.readSize .q (stack actual)) = true

theorem coefficient_preserved (path : LinkedReplay (family base) parent.authority parent.cpu seen actual) (upper : Bool) :
    readLimbs actual.mem (coefficient parent.cpu upper).base = readLimbs parent.cpu.mem (coefficient parent.cpu upper).base := by
  have fits : (if upper then 48 else 0) + 48 ≤ (inputRegion parent.cpu).bytes := by cases upper <;> simp [inputRegion]
  apply stable_limbs path _ (regionSlice_valid _ _ _ parent.inputValid fits)
  · exact fun p hit => parent.input_readonly p (regionSlice_inside _ _ _ parent.inputValid fits p hit)
  · change 48 ≤ 48
    decide

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem component_ready (path : LinkedReplay (family base) parent.authority parent.cpu seen actual)
    {upper : Bool} (setup : CallRegisters parent upper actual) : ChildPoint parent upper actual := by
  refine ⟨setup.pc, setup.live, setup.sp, setup.input, setup.output, setup.target, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    exact path.keeps_code (parent.code_authority (.sign r)) (parent.images (.sign r))
  · rw [coefficient_preserved path upper]
    cases upper
    · exact parent.lowCanonical
    · exact parent.highCanonical
  · exact (stable_limbs path _ parent.constantsValid parent.pool_readonly (by change 48 ≤ 56; decide)).trans parent.parentModulus
  · have words := stable_limbs path _ parent.childConstantsValid parent.child_pool_readonly (by change 48 ≤ 56; decide)
    exact words.trans parent.modulusImage
  · have word := stable_word path _ parent.childConstantsValid parent.child_pool_readonly 48 (by change 48 + 8 ≤ 56; decide)
    have preserved : Crypto.BlsFpMul.X86_64.StandardCall.constantWord actual
        (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (Crypto.BlsFpSignBit.X86_64.StandardCall.canonicalBase (signBase base))) 48 =
        Crypto.BlsFpMul.X86_64.StandardCall.constantWord parent.cpu
        (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (Crypto.BlsFpSignBit.X86_64.StandardCall.canonicalBase (signBase base))) 48 := by
      simpa only [Crypto.BlsFpMul.X86_64.StandardCall.constantWord, childPool, Crypto.BlsFpSignBit.X86_64.StandardCall.childConstantsRegion,
        Crypto.BlsFpCanonical.X86_64.StandardCall.constantsRegion, Crypto.BlsFpMul.X86_64.StandardCall.poolRegion,
        BitVec.ofNat_add, BitVec.add_assoc] using word
    exact preserved.trans parent.inverseImage

end Crypto.BlsFp2SignBit.X86_64.StandardCall
