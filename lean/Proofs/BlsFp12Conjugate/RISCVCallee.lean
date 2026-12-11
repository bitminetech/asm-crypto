import Proofs.BlsFp12Conjugate.RISCVPrepare
import Proofs.BlsFp6NegStandard.RISCVReturn

namespace Crypto.BlsFp12Conjugate.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (coefficientRegion readFp2)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

set_option maxRecDepth 18000

structure Boundary (s : CPU) : Prop where
  evenPC : s.pc.toNat % 2 = 0
  evenLink : (s.reg 1#5).toNat % 2 = 0
  sourceValid : (left s).Valid
  outputValid : (destination s).Valid
  stackValid : (stack s).Valid
  constantsValid : (constants s).Valid
  separate : (destination s).Disjoint (left s)
  stackInput : (stack s).Disjoint (left s)
  stackOutput : (stack s).Disjoint (destination s)
  stackConstants : (stack s).Disjoint (constants s)
  outputConstants : (destination s).Disjoint (constants s)
  canonicalInput : (readLimbs s.mem (input s)).canonical
  modulus : readWords s.mem (constants s).base = modulusWords

theorem outer_addr (s : CPU) : (outerFrame s).base = savedBase s := by
  simp only [outerFrame, stack, slice, savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -336#64 + 224#64 = -112#64 by decide]

theorem outer_valid (s : CPU) (b : Boundary s) : (outerFrame s).Valid :=
  slice_valid _ 224 112 b.stackValid (by change 224+112 ≤ 336; decide) (by decide)

theorem outer_inside (s : CPU) (b : Boundary s) {p : Addr} (h : (outerFrame s).Contains p) :
    (stack s).Contains p :=
  slice_inside _ 224 112 b.stackValid (by change 224+112 ≤ 336; decide) (by decide) p h

theorem inner_inside (s : CPU) (b : Boundary s) {p : Addr} (h : (nestedStack s).Contains p) :
    (stack s).Contains p :=
  slice_inside _ 0 224 b.stackValid (by change 0+224 ≤ 336; decide) (by decide) p h

theorem spilled_cells (s : CPU) (b : Boundary s) (p : Addr) (outside : ¬(outerFrame s).Contains p) :
    (frameMemory s).cells p = s.mem.cells p := by
  have away := caller_outside_delta _ (outer_valid s b) p outside
  rw [outer_addr] at away
  exact writeWords_outside _ _ _ _ _ (Nat.le_trans (by decide : 8 * 13 ≤ 112) away)

theorem child_cells (s : CPU) (b : Boundary s) (head : Prepared s) (p : Addr)
    (outsideStack : ¬(stack s).Contains p) (outsideLow : ¬(low (output s)).Contains p) :
    (child s).mem.cells p = s.mem.cells p := by
  rw [child_mem s head]
  exact (copied_outside (frameMemory s) (output s) (input s) 36 (low_valid b.outputValid) p outsideLow).trans
    (spilled_cells s b p (fun h => outsideStack (outer_inside s b h)))

structure CalleeReady (s : CPU) : Prop where
  source : Crypto.BlsFp6NegStandard.RISCV64.left (child s) = high (input s)
  target : Crypto.BlsFp6NegStandard.RISCV64.destination (child s) = high (output s)
  stack : Crypto.BlsFp6NegStandard.RISCV64.stack (child s) = nestedStack s
  constants : Crypto.BlsFp6NegStandard.RISCV64.constants (child s) = constants s
  boundary : Crypto.BlsFp6NegStandard.RISCV64.Boundary (child s)
  words : Crypto.BlsFp6Neg.readFp6 (child s).mem (highAddress (input s)) =
    Crypto.BlsFp6Neg.readFp6 s.mem (highAddress (input s))

private theorem even_offset (x : Addr) {n : Nat} (h : x.toNat % 2 = 0) (he : n % 2 = 0) :
    (x + BitVec.ofNat 64 n).toNat % 2 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
  omega

set_option maxHeartbeats 3500000 in
theorem ready_callee (s : CPU) (b : Boundary s) (p : Prepared s) : CalleeReady s := by
  have source : Crypto.BlsFp6NegStandard.RISCV64.left (child s) = high (input s) := by
    change Region.mk ((child s).reg 10#5) 288 = Region.mk (highAddress (input s)) 288
    rw [child_reg s 10#5 (by decide)]
    exact congrArg (fun addr => Region.mk addr 288) p.source
  have target : Crypto.BlsFp6NegStandard.RISCV64.destination (child s) = high (output s) := by
    change Region.mk ((child s).reg 11#5) 288 = Region.mk (highAddress (output s)) 288
    rw [child_reg s 11#5 (by decide)]
    exact congrArg (fun addr => Region.mk addr 288) p.target
  have stk : Crypto.BlsFp6NegStandard.RISCV64.stack (child s) = nestedStack s := by
    simp only [Crypto.BlsFp6NegStandard.RISCV64.stack, child_reg s 2#5 (by decide), p.stack,
      savedBase, nestedStack, slice, stack, BitVec.sub_sub]
    change Region.mk (s.reg 2#5 - (112#64 + 224#64)) 224 = Region.mk (s.reg 2#5 - 336#64 + 0#64) 224
    rw [show 112#64 + 224#64 = 336#64 by decide, BitVec.add_zero]
  have table : Crypto.BlsFp6NegStandard.RISCV64.constants (child s) = constants s := by
    simp only [Crypto.BlsFp6NegStandard.RISCV64.constants, Crypto.BlsFp6NegStandard.RISCV64.calleeAddr,
      constants, child_pc s p]
  have words : Crypto.BlsFp6Neg.readFp6 (child s).mem (highAddress (input s)) =
      Crypto.BlsFp6Neg.readFp6 s.mem (highAddress (input s)) := by
    rw [readFp6_common (child s).mem, readFp6_common s.mem]
    apply readFp6_agree _ _ _ (high_valid b.sourceValid)
    intro addr inside
    exact child_cells s b p addr (fun hit => b.stackInput addr ⟨hit, held_high b.sourceValid inside⟩)
      (fun hit => low_high_separate b.sourceValid (.inr b.separate) addr ⟨hit, inside⟩)
  refine ⟨source, target, stk, table, ?_, words⟩
  constructor
  · rw [child_pc s p, calleeAddr]
    have imm : BitVec.ofInt 64 riscvReferenceDelta = BitVec.ofNat 64 32128 := by decide +kernel
    rw [imm]
    exact even_offset s.pc b.evenPC (by decide : 32128 % 2 = 0)
  · rw [child_link s p]
    exact even_offset s.pc b.evenPC (by decide : 70 % 2 = 0)
  · rw [target]; exact high_valid b.outputValid
  · rw [source]; exact high_valid b.sourceValid
  · rw [stk]; exact slice_valid _ 0 224 b.stackValid (by change 0+224 ≤ 336; decide) (by decide)
  · rw [table]; exact b.constantsValid
  · rw [stk, source]
    exact fun addr hit => b.stackInput addr ⟨inner_inside s b hit.1, held_high b.sourceValid hit.2⟩
  · rw [stk, target]
    exact fun addr hit => b.stackOutput addr ⟨inner_inside s b hit.1, held_high b.outputValid hit.2⟩
  · rw [stk, table]
    exact fun addr hit => b.stackConstants addr ⟨inner_inside s b hit.1, hit.2⟩
  · rw [target, table]
    exact fun addr hit => b.outputConstants addr ⟨held_high b.outputValid hit.1, hit.2⟩
  · rw [target, source]
    exact fun addr both => b.separate addr ⟨held_high b.outputValid both.1, held_high b.sourceValid both.2⟩
  · intro lane
    rw [source]
    have canon : (Crypto.BlsFp6Neg.readFp6 (child s).mem (highAddress (input s))).canonical := by
      rw [words]
      exact b.canonicalInput.2
    obtain ⟨first, second, third⟩ := canon
    fin_cases lane
    · exact first
    · exact second
    · exact third
  · rw [table, ← b.modulus]
    apply words_agree _ _ b.constantsValid
    intro addr inside
    exact child_cells s b p addr (fun hit => b.stackConstants addr ⟨hit, inside⟩)
      (fun hit => b.outputConstants addr ⟨held_low hit, inside⟩)

end Crypto.BlsFp12Conjugate.RISCV64
