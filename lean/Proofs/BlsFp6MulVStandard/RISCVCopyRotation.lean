import Proofs.BlsFp6MulVStandard.RISCVChild

namespace Crypto.BlsFp6MulVStandard.RISCV64

open Crypto.Baseline (Region)
open Crypto.BlsFp6MulV.RISCV64 (Phase phase_effect)
open Crypto.BlsFp6MulV (copyRotation rotation_reads rotate)

structure Boundary (s : Crypto.RISCV64.CPU) : Prop where
  sourceValid : (Crypto.BlsFp6Neg.fullRegion (input s)).Valid
  resultValid : (Crypto.BlsFp6Neg.fullRegion (output s)).Valid
  stackValid : (stack s).Valid
  separate : (Crypto.BlsFp6Neg.fullRegion (output s)).Disjoint (Crypto.BlsFp6Neg.fullRegion (input s))
  stackResult : (stack s).Disjoint (Crypto.BlsFp6Neg.fullRegion (output s))
  stackSource : (stack s).Disjoint (Crypto.BlsFp6Neg.fullRegion (input s))
  evenReturn : (s.reg 1#5).toNat % 2 = 0
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Neg (fullRegion fp2Region readFp6 readFp2 fp2_bytes_agree coefficients_disjoint)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside copiedRegion copyWords)

theorem local_base (s : CPU) : (scratch s).base = temporary s := by
  simp only [scratch, stack, slice, temporary, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem local_region (s : CPU) : scratch s = fp2Region (temporary s) := by
  change Region.mk (scratch s).base 96 = _
  rw [local_base]; rfl


def afterHigh (s : CPU) := Phase.high.run (afterChild s)
def afterMiddle (s : CPU) := Phase.middle.run (afterHigh s)
def afterCopy (s : CPU) := Phase.low.run (afterMiddle s)

structure RotationBetween (s curr h m out : CPU) : Prop where
  high : Phase.high.Effect curr h
  middle : Phase.middle.Effect h m
  low : Phase.low.Effect m out
  path : Path s curr (phaseEvents .high curr ++ phaseEvents .middle h ++ phaseEvents .low m) out
  memory : out.mem = copyRotation curr.mem (output s) (input s) (temporary s)
  stack : out.reg 2#5 = temporary s
  cursor : out.pc = s.pc + 120#64

abbrev Rotation (s : CPU) := RotationBetween s (afterChild s) (afterHigh s) (afterMiddle s) (afterCopy s)

private theorem read_slice {m : Arm64.Memory} {r : Region} (read : ReadWindow r m)
    (off : Nat) (align : off % 8 = 0) (fit : off + 96 ≤ r.bytes) :
    ReadWindow (copiedRegion (r.base + BitVec.ofNat 64 off) 12) m := by
  intro x aligned room
  change (Access.read (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 x) .double).permitted m = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact read _ (by omega) (by change x+8 ≤ 96 at room; omega)

private theorem write_slice {m : Arm64.Memory} {r : Region} (write : WriteWindow r m)
    (off : Nat) (align : off % 8 = 0) (fit : off + 96 ≤ r.bytes) :
    WriteWindow (copiedRegion (r.base + BitVec.ofNat 64 off) 12) m := by
  intro x aligned room
  change (Access.write (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 x) .double).permitted m = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact write _ (by omega) (by change x+8 ≤ 96 at room; omega)

private theorem copy_fit {base : Addr} (valid : (fullRegion base).Valid) (off : Nat) (fit : off+96 ≤ 288) :
    (copiedRegion (base + BitVec.ofNat 64 off) 12).Valid :=
  slice_valid (fullRegion base) off 96 valid fit (by decide)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
attribute [local irreducible] afterChild Phase.run

private structure PhaseExecution (kind : Phase) (start curr : CPU) : Prop where
  effect : kind.Effect curr (kind.run curr)
  path : Path start curr (phaseEvents kind curr) (kind.run curr)

private theorem rotate_high (s curr : CPU) (b : Boundary s)
    (pc : curr.pc = s.pc + 42#64) (src : Phase.high.source curr = input s + 96#64)
    (dst : Phase.high.target curr = output s + 192#64)
    (placed : Placed s curr) (p : Permissions s curr) : PhaseExecution .high s curr := by
  have hiSrc : (copiedRegion (Phase.high.source curr) 12).Valid := by rw [src]; exact copy_fit b.sourceValid 96 (by decide)
  have hiDst : (copiedRegion (Phase.high.target curr) 12).Valid := by rw [dst]; exact copy_fit b.resultValid 192 (by decide)
  have apart : (copiedRegion (Phase.high.target curr) 12).Disjoint (copiedRegion (Phase.high.source curr) 12) := by
    rw [dst, src]
    exact coefficients_disjoint b.resultValid b.sourceValid (.inr b.separate) 2 1 (by decide)
  refine ⟨phase_effect .high curr hiDst hiSrc apart, phase_path .high pc placed hiSrc hiDst apart ?_ ?_⟩
  · rw [src]; exact read_slice p.input 96 (by decide) (by change 96+96 ≤ 288; decide)
  · rw [dst]; exact write_slice p.output 192 (by decide) (by change 192+96 ≤ 288; decide)

private theorem rotate_middle (s curr : CPU) (b : Boundary s)
    (pc : curr.pc = s.pc + 70#64) (src : Phase.middle.source curr = input s)
    (dst : Phase.middle.target curr = output s + 96#64)
    (placed : Placed s curr) (p : Permissions s curr) : PhaseExecution .middle s curr := by
  have midSrc : (copiedRegion (Phase.middle.source curr) 12).Valid := by
    rw [src]; simpa only [BitVec.add_zero] using copy_fit b.sourceValid 0 (by decide)
  have midDst : (copiedRegion (Phase.middle.target curr) 12).Valid := by rw [dst]; exact copy_fit b.resultValid 96 (by decide)
  have apart : (copiedRegion (Phase.middle.target curr) 12).Disjoint (copiedRegion (Phase.middle.source curr) 12) := by
    rw [dst, src]
    have h := coefficients_disjoint b.resultValid b.sourceValid (.inr b.separate) 1 0 (by decide)
    simpa [Crypto.BlsFp6Neg.coefficientRegion, Crypto.BlsFp6Neg.coefficientOffset] using h
  refine ⟨phase_effect .middle curr midDst midSrc apart, phase_path .middle pc placed midSrc midDst apart ?_ ?_⟩
  · rw [src]; simpa only [BitVec.add_zero] using read_slice p.input 0 (by decide) (by change 0+96 ≤ 288; decide)
  · rw [dst]; exact write_slice p.output 96 (by decide) (by change 96+96 ≤ 288; decide)

private theorem rotate_low (s curr : CPU) (b : Boundary s)
    (pc : curr.pc = s.pc + 96#64) (src : Phase.low.source curr = temporary s)
    (dst : Phase.low.target curr = output s)
    (placed : Placed s curr) (p : Permissions s curr) : PhaseExecution .low s curr := by
  have lowSrc : (copiedRegion (Phase.low.source curr) 12).Valid := by
    rw [src, ← local_base]
    exact slice_valid _ 32 96 b.stackValid (by change 32+96 ≤ 240; decide) (by decide)
  have lowDst : (copiedRegion (Phase.low.target curr) 12).Valid := by
    rw [dst]; simpa only [BitVec.add_zero] using copy_fit b.resultValid 0 (by decide)
  have apart : (copiedRegion (Phase.low.target curr) 12).Disjoint (copiedRegion (Phase.low.source curr) 12) := by
    rw [dst, src, ← local_base]
    intro addr h
    have scratch : (scratch s).Contains addr := h.2
    have out : (slice (fullRegion (output s)) 0 96).Contains addr := by
      simpa only [slice, BitVec.add_zero] using h.1
    exact b.stackResult addr ⟨slice_inside _ 32 96 b.stackValid (by change 32+96 ≤ 240; decide) (by decide) _ scratch,
      slice_inside _ 0 96 b.resultValid (by change 0+96 ≤ 288; decide) (by decide) _ out⟩
  refine ⟨phase_effect .low curr lowDst lowSrc apart, phase_path .low pc placed lowSrc lowDst apart ?_ ?_⟩
  · rw [src, ← local_base]; exact read_slice p.stackRead 32 (by decide) (by change 32+96 ≤ 240; decide)
  · rw [dst]
    simpa only [BitVec.add_zero] using write_slice p.output 0 (by decide) (by change 0+96 ≤ 288; decide)

private theorem combine_stages (s curr h m out : CPU) (pc : curr.pc = s.pc + 42#64)
    (stk : curr.reg 2#5 = temporary s) (src : curr.reg 18#5 = input s) (dst : curr.reg 9#5 = output s)
    (hi : Phase.high.Effect curr h) (mid : Phase.middle.Effect h m) (lo : Phase.low.Effect m out)
    (p₁ : Path s curr (phaseEvents .high curr) h) (p₂ : Path s h (phaseEvents .middle h) m)
    (p₃ : Path s m (phaseEvents .low m) out) : RotationBetween s curr h m out := by
  have hsrc : Phase.high.source curr = input s + 96#64 := congrArg (· + 96#64) src
  have hdst : Phase.high.target curr = output s + 192#64 := congrArg (· + 192#64) dst
  have msrc : Phase.middle.source h = input s := hi.savedSrc.trans src
  have mdst : Phase.middle.target h = output s + 96#64 := congrArg (· + 96#64) (hi.savedDst.trans dst)
  have lsrc : Phase.low.source m = temporary s := (mid.stack.trans hi.stack).trans stk
  have ldst : Phase.low.target m = output s := (mid.savedDst.trans hi.savedDst).trans dst
  refine ⟨hi, mid, lo, p₁.append (p₂.append p₃), ?_, ((lo.stack.trans mid.stack).trans hi.stack).trans stk, ?_⟩
  · rw [lo.memory, mid.memory, hi.memory, ldst, lsrc, mdst, msrc, hdst, hsrc]
    rfl
  · rw [lo.pc, mid.pc, hi.pc, pc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

theorem rotation_effect (s : CPU) (b : Boundary s) (c : ChildState s (afterChild s))
    (placed : Placed s (afterChild s)) (p : Permissions s (afterChild s)) : Rotation s := by
  let h := afterHigh s
  let m := afterMiddle s
  let out := afterCopy s
  let curr := afterChild s
  have src₁ : Phase.high.source curr = input s + 96#64 := congrArg (· + 96#64) c.src
  have dst₁ : Phase.high.target curr = output s + 192#64 := congrArg (· + 192#64) c.dst
  obtain ⟨hi, path₁⟩ := rotate_high s curr b c.cursor src₁ dst₁ placed p
  have hi : Phase.high.Effect curr h := hi
  have path₁ : Path s curr (phaseEvents .high curr) h := path₁
  have src₂ : Phase.middle.source h = input s := hi.savedSrc.trans c.src
  have dst₂ : Phase.middle.target h = output s + 96#64 := congrArg (· + 96#64) (hi.savedDst.trans c.dst)
  have pc₂ : h.pc = s.pc + 70#64 := by rw [hi.pc, c.cursor, BitVec.add_assoc]; rfl
  have p₂ : Permissions s h := Path.keeps_permissions path₁ p
  have map₂ : Placed s h := Path.keeps_placed path₁ placed
  obtain ⟨mid, path₂⟩ := rotate_middle s h b pc₂ src₂ dst₂ map₂ p₂
  have mid : Phase.middle.Effect h m := mid
  have path₂ : Path s h (phaseEvents .middle h) m := path₂
  have src₃ : Phase.low.source m = temporary s := (mid.stack.trans hi.stack).trans c.stack
  have dst₃ : Phase.low.target m = output s := (mid.savedDst.trans hi.savedDst).trans c.dst
  have pc₃ : m.pc = s.pc + 96#64 := by rw [mid.pc, pc₂, BitVec.add_assoc]; rfl
  have p₃ : Permissions s m := Path.keeps_permissions path₂ p₂
  have map₃ : Placed s m := Path.keeps_placed path₂ map₂
  obtain ⟨lo, path₃⟩ := rotate_low s m b pc₃ src₃ dst₃ map₃ p₃
  have lo : Phase.low.Effect m out := lo
  have path₃ : Path s m (phaseEvents .low m) out := path₃
  exact combine_stages s curr h m out c.cursor c.stack c.src c.dst hi mid lo path₁ path₂ path₃

theorem rotated_words (s : CPU) (b : Boundary s) (childState : ChildState s (afterChild s)) (i : Inputs s) (r : Rotation s) :
    readFp6 (afterCopy s).mem (output s) = rotate (readFp6 s.mem (input s)) := by
  have memory : (afterCopy s).mem = copyRotation (afterChild s).mem (output s) (input s) (temporary s) := r.memory
  rw [memory, rotation_reads _ _ _ _ b.resultValid b.sourceValid (by
    rw [← local_region]; exact slice_valid _ 32 96 b.stackValid (by change 32+96 ≤ 240; decide) (by decide))
    (fun addr h => by
      have hit : (scratch s).Contains addr := (local_region s).symm ▸ h.2
      exact b.stackResult addr
        ⟨slice_inside _ 32 96 b.stackValid (by change 32+96 ≤ 240; decide) (by decide) _ hit, h.1⟩)
    (.inr b.separate), childState.values]
  have same (off : Nat) (fits : off + 96 ≤ 288) :
      readFp2 (afterChild s).mem (input s + BitVec.ofNat 64 off) = readFp2 s.mem (input s + BitVec.ofNat 64 off) := by
    apply fp2_bytes_agree _ _ (slice_valid (fullRegion (input s)) off 96 b.sourceValid fits (by decide))
    intro addr hit
    have away : ¬(stack s).Contains addr := fun h => b.stackSource addr ⟨h,
      slice_inside _ off 96 b.sourceValid fits (by decide) _ hit⟩
    apply (childState.outside addr (fun h => away (slice_inside _ 0 32 b.stackValid
      (by change 0+32 ≤ 240; decide) (by decide) _ h)) (fun h => away (slice_inside _ 32 96 b.stackValid
      (by change 32+96 ≤ 240; decide) (by decide) _ h))).trans
    exact before_child s i (entered_effect s) addr away
  have zero := same 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at zero
  rw [zero, same 96 (by decide)]
  simp only [rotate, readFp6, Crypto.BlsFp6Neg.gatherFp6, Crypto.BlsFp6Neg.coefficientRegion,
    Crypto.BlsFp6Neg.coefficientOffset]
  rw [show BitVec.ofNat 64 (96 * (0 : Fin 3).val) = 0#64 from rfl, BitVec.add_zero]
  rfl

end Crypto.BlsFp6MulVStandard.RISCV64
