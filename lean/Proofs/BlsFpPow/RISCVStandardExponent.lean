import Proofs.BlsFpPow.RISCVStandardDigitPath
import Proofs.BlsFpPow.ExponentLayout

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute examine examine_effect exponentAddress)

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul (limbs)
open Crypto.BlsFpNeg (Words)

def Invocation.exponentWords {base : Addr} (c : Invocation base) : Words :=
  readLimbs c.cpu.mem (exponentArea c.cpu).base

private theorem initial_exponent_word {base : Addr} (c : Invocation base) (i : Fin 6) :
    c.cpu.mem.read64 ((exponentArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (limbs c.exponentWords)[i.val]'(by simpa [limbs] using i.isLt) := by
  fin_cases i <;> simp [Invocation.exponentWords, readLimbs, limbs]

theorem exponent_word_at {base : Addr} (c : Invocation base) {s : CPU} (frame : CallerFrame c s) (i : Fin 96) :
    s.mem.read64 (exponentAddress s i.val) = exponentWord c.exponentWords.value (i.val / 16) := by
  let limb : Fin 6 := ⟨i.val / 16, by have := i.isLt; omega⟩
  have bound : 8 * (i.val / 16) + 8 ≤ (exponentArea c.cpu).bytes := by
    change _ ≤ 48
    have := i.isLt
    omega
  have held : ReadSame s.mem c.cpu.mem (exponentArea c.cpu) :=
    fun p yes => frame.work.external p (fun other => c.stackExponent p ⟨other, yes⟩)
  have address : s.reg 18 = (exponentArea c.cpu).base := frame.exponent
  rw [exponentAddress, address, held.word c.exponent.extent _ bound]
  exact (initial_exponent_word c limb).trans (exponent_from_limbs c.exponentWords limb).symm

def LatchSite.code (site : LatchSite) : List Op := [decrement, site.jump]

def LatchSite.out (site : LatchSite) (s : CPU) : CPU := site.jump.step (decrement.step s)

private theorem decrement_fetch : FetchLinear decrement :=
  ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩

private theorem latch_jump_fetch (site : LatchSite) : FetchOnly site.jump := by
  cases site <;> exact ⟨fun _ => rfl, by decide⟩

set_option maxRecDepth 16000 in
theorem LatchSite.layout (site : LatchSite) :
    (addresses site.code site.offset).map parse = site.code.map some ∧
      site.offset % 2 = 0 ∧ site.offset + 6 ≤ Crypto.Keccak256.byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2 := by
  cases site <;> decide +kernel

set_option maxRecDepth 16000 in
theorem LatchSite.path {base : Addr} (site : LatchSite) (c : Invocation base) {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) (code : Code base s)
    (place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) :
    Serial base s (observations site.code s) (site.out s) := by
  have ⟨checked, aligned, fits⟩ := site.layout
  have head := fetch_one c pc aligned (by change site.offset + 2 ≤ _; omega) place decrement_fetch.toFetchOnly
  have nextPC : (decrement.step s).pc = base + BitVec.ofNat 64 (site.offset + 2) := by
    rw [decrement_fetch.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have unchanged := decrement_fetch.memory s
  have nextPlace := unchanged.symm ▸ place
  have tail := fetch_one c nextPC (by omega) (by change site.offset + 2 + 4 ≤ _; omega)
    nextPlace (latch_jump_fetch site)
  exact checked_fragment checked code place ⟨pc, head, nextPC, tail, trivial⟩

theorem LatchSite.next_index (site : LatchSite) {s : CPU} (i : Fin 96)
    (initial : s.reg 19 = BitVec.ofNat 64 i.val) (positive : 0 < i.val) :
    (site.out s).reg 19 = BitVec.ofNat 64 (i.val - 1) := by
  unfold LatchSite.out
  rw [(latch_effect s site i initial).counter, initial]
  have product : BitVec.ofNat 64 i.val = BitVec.ofNat 64 (i.val - 1) + 1#64 := by
    rw [← show BitVec.ofNat 64 1 = 1#64 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel positive]
  rw [product, BitVec.add_sub_cancel]

end Crypto.BlsFpPow.RISCV64.Standard
