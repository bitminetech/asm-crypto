import Proofs.BlsFp2MulFp.RISCVFootprints
import Proofs.BlsFp2MulFp.RISCVOuterFrame
import Proofs.BlsFp2MulFp.RISCVScalarRegisters
import Proofs.BlsFp2MulFp.RISCVMontgomery

namespace Crypto.BlsFp2MulFp.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations run_core)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.Kzg.FrMul.RISCV64 (savedStack read_outside_stack)
open Crypto.ARM64.Imported (caller_region_contains_offset)

open Crypto.BlsFp2MulFp.ARM64 (Destination Left Right)

structure PoolReady (start curr : CPU) : Prop where
  words : readLimbs curr.mem (constants start).base = modulusWords
  inverse : curr.mem.read64 ((constants start).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem PoolReady.of_path {base : Addr} (c : Invocation base) {t : CPU} {events : List (List Access)}
    (path : Path c.cpu c.cpu events t) : PoolReady c.cpu t := by
  have retained := (path.outer_frame c.authority).2
  have outside (p : Addr) (inPool : (constants c.cpu).Contains p) :
      ¬ (parameters c.cpu).exclusive p := by
    intro hit
    rcases hit with result | scratch
    · exact c.resultSepPool _ ⟨result, inPool⟩
    · exact c.stackSepPool _ ⟨scratch, inPool⟩
  have lowValid : (fieldRegion (constants c.cpu).base).Valid := by
    have full := c.constantValid
    change (constants c.cpu).base.toNat + 56 ≤ 2^64 at full
    change (constants c.cpu).base.toNat + 48 ≤ 2^64
    omega
  refine ⟨?_, ?_⟩
  · rw [← c.modulusValue]
    apply read_field_agree _ lowValid
    intro p hp
    apply retained p
    apply outside
    change (constants c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (constants c.cpu).base.toNat + 48 at hp
    change (constants c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (constants c.cpu).base.toNat + 56
    exact ⟨hp.1, by have := hp.2; omega⟩
  · rw [← c.negInverseValue]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    apply retained _
    apply outside _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.constantValid _ (by change 48 + i.val < 56; have := i.isLt; omega)

private theorem multiply_inputs (s : CPU) (foot : Crypto.BlsFpMul.RISCV64.Footprints s)
    (modulus : Crypto.BlsFpMul.RISCV64.readLimbs s.mem (Crypto.BlsFpMul.RISCV64.poolAddress s) = modulusWords)
    (inverse : s.mem.read64 (Crypto.BlsFpMul.RISCV64.poolAddress s + 48#64) =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse)
    (right : (Crypto.BlsFpMul.RISCV64.readLimbs s.mem (s.reg 12)).value < BlsFpNeg.modulus) :
    Crypto.BlsFpMul.RISCV64.Inputs s := by
  have poolRead := Crypto.BlsFpMul.RISCV64.load_limbs_outside s foot.stack
    (Crypto.BlsFpMul.RISCV64.constantRegion s) foot.constants foot.constantsSeparate
      (by change 48 ≤ 56; decide)
  have inverseRead := read_outside_stack s foot.stack
    (Crypto.BlsFpMul.RISCV64.constantRegion s) foot.constants foot.constantsSeparate 48
      (by change 48+8 ≤ 56; decide)
  have rhs := Crypto.BlsFpMul.RISCV64.load_limbs_outside s foot.stack
    (Crypto.BlsFpMul.RISCV64.rightRegion s) foot.right foot.rightSeparate (by change 48 ≤ 48; decide)
  exact ⟨poolRead.trans modulus, inverseRead.trans inverse,
    (congrArg Words.value rhs).symm ▸ right⟩

set_option maxRecDepth 17000 in
set_option maxHeartbeats 8500000 in
theorem run_leaf {base : Addr} (c : Invocation base) {curr : CPU} (site : Site)
    (ptrs : Pointers c.cpu curr) (ready : CallReady site c.cpu curr)
    (loaded : Placed c.cpu (actualEntry site curr))
    (allowed : Permissions c.cpu (actualEntry site curr)) (pool : PoolReady c.cpu (actualEntry site curr))
    (canB : (readLimbs (actualEntry site curr).mem ((actualEntry site curr).reg 12)).value < modulus) :
    let entry := actualEntry site curr
    let out := runDecoded montgomeryCode entry
    Path c.cpu entry (observations montgomeryCode entry) out ∧
      Nonempty (ScalarResult entry out) ∧ CapturedRegisters entry out := by
  let entry := actualEntry site curr
  have srcA : entry.reg 11 = (Left site).base (layout c.cpu) :=
    ready.left.trans (ptrs.left site)
  have srcB : entry.reg 12 = (Right site).base (layout c.cpu) :=
    ready.right.trans (ptrs.scalar)
  have dst : entry.reg 10 = (Destination site).base (layout c.cpu) :=
    ready.destination.trans (ptrs.destination site)
  have readA (off : Nat) (aligned : off%8 = 0) (fits : off+8 ≤ 48) :
      (Access.read (entry.reg 11 + BitVec.ofNat 64 off) .double).permitted entry.mem = true := by
    rw [srcA]
    exact (operand_windows allowed site off aligned fits).1
  have readB (off : Nat) (aligned : off%8 = 0) (fits : off+8 ≤ 48) :
      (Access.read (entry.reg 12 + BitVec.ofNat 64 off) .double).permitted entry.mem = true := by
    rw [srcB]
    exact (operand_windows allowed site off aligned fits).2
  have writeResult (off : Nat) (aligned : off%8 = 0) (fits : off+8 ≤ 48) :
      (Access.write (entry.reg 10 + BitVec.ofNat 64 off) .double).permitted entry.mem = true := by
    rw [dst]
    exact result_window allowed site off aligned fits
  change Path c.cpu entry (observations montgomeryCode entry) (runDecoded montgomeryCode entry) ∧
    Nonempty (ScalarResult entry (runDecoded montgomeryCode entry)) ∧
    CapturedRegisters entry (runDecoded montgomeryCode entry)
  have atLeaf : entry.pc = Image.montgomery.addr c.cpu := ready.callee
  have address : Crypto.BlsFpMul.RISCV64.poolAddress entry = (constants c.cpu).base := by
    unfold Crypto.BlsFpMul.RISCV64.poolAddress
    rw [atLeaf, ← exact_constants c.cpu]
  have foot := mul_footprints c site ready ptrs
  have input := multiply_inputs entry foot (by rw [address]; exact pool.words)
    (by rw [address]; exact pool.inverse) canB
  have access : Crypto.BlsFpMul.RISCV64.CallGrants entry := by
    refine ⟨readA, readB, ?_, writeResult, ?_, ?_⟩
    · intro off aligned fits
      rw [address]
      exact allowed.table _ aligned fits
    · intro off aligned fits
      change (Access.read ((savedStack (actualEntry site curr)) + BitVec.ofNat 64 off) .double).permitted _ = _
      rw [leaf_stack_base site ready ptrs, show (layout c.cpu).spill.base = (stack c.cpu).base by
        simp [layout, Crypto.BlsFp12Conjugate.slice]]
      exact allowed.stackRead _ aligned (by change _ ≤ 192; omega)
    · intro off aligned fits
      change (Access.write ((savedStack (actualEntry site curr)) + BitVec.ofNat 64 off) .double).permitted _ = _
      rw [leaf_stack_base site ready ptrs, show (layout c.cpu).spill.base = (stack c.cpu).base by
        simp [layout, Crypto.BlsFp12Conjugate.slice]]
      exact allowed.stackWrite _ aligned (by change _ ≤ 192; omega)
  obtain ⟨answer, path, numeric⟩ := execute_montgomery loaded atLeaf input access
  change Path c.cpu entry (observations montgomeryCode entry) (runDecoded montgomeryCode entry) ∧ _ ∧ _
  have step : runDecoded montgomeryCode entry = _ := run_core _ _
  rw [step]
  exact ⟨path, multiplication_value foot numeric, multiplication_registers foot numeric⟩

end Crypto.BlsFp2MulFp.RISCV64
