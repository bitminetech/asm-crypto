import Proofs.BlsFp2Inverse.RISCVStage
import Proofs.BlsFp2Inverse.RISCVScalarWindows

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations run_core run_keeps_register)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)
open Crypto.BlsFp2Inverse.ARM64 (MemoryStep valueAt)
open Crypto.BlsFp2Mul (FieldWrite fieldRegion)
open Crypto.BlsFpNeg (Words modulus modulusWords ofLE_words negateWords neg_mask_eq_reference Valid Result)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp2Neg.RISCV64.Coefficient (tableAddr)

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

abbrev addCode := Crypto.BlsFpAdd.RISCV64.code
abbrev negCode := Crypto.BlsFp2Neg.RISCV64.Coefficient.code

def headTrace (site : Site) (s : CPU) := observations (arguments site ++ [call site]) s

def addTrace (s : CPU) := headTrace .norm s ++ observations addCode (entered .norm s)
def negTrace (s : CPU) := headTrace .imag s ++ observations negCode (entered .imag s)

theorem add_stage {base : Addr} {c : Invocation base} {s : CPU} (ready : Ready c .norm s)
    (left : valueAt (layout c.cpu) s.mem (.temporary 0) < modulus)
    (right : valueAt (layout c.cpu) s.mem (.temporary 48) < modulus) :
    let out := runDecoded addCode (entered .norm s)
    Native c s (addTrace s) out ∧ Stage c .norm s out := by
  let entry := entered .norm s
  let out := runDecoded addCode entry
  obtain ⟨leading, ctx, regs⟩ := start_site ready
  have ptr := binary_operands (.inr rfl) regs
  have leftValue : (readLimbs entry.mem (entry.reg 11#5)).value =
      valueAt (layout c.cpu) s.mem (.temporary 0) := by
    rw [show entry.reg 11#5 = _ from ptr.left, regs.memory]
    exact slot_value (.temporary 0) (by decide)
  have rightValue : (readLimbs entry.mem (entry.reg 12#5)).value =
      valueAt (layout c.cpu) s.mem (.temporary 48) := by
    rw [show entry.reg 12#5 = _ from ptr.right, regs.memory]
    exact slot_value (.temporary 48) (by decide)
  have table : readLimbs entry.mem (Crypto.BlsFpAdd.RISCV64.constantAddr entry.pc) = modulusWords := by
    rw [show entry.pc = _ from regs.pc, show target .norm base = codeBase base .add by rfl, (scalar_pool base).1]
    exact ctx.pool
  have boundL : (readLimbs entry.mem (entry.reg 11#5)).value < modulus := leftValue.symm ▸ left
  have boundR : (readLimbs entry.mem (entry.reg 12#5)).value < modulus := rightValue.symm ▸ right
  have run : Replay (codeBytes .add) (codeBase base .add) entry (observations addCode entry) out :=
    fragment_replay Crypto.BlsFpAdd.RISCV64.checked_image (by simpa using regs.pc)
      (ctx.mapped.encoded .add) (ctx.mapped.grants c .add)
      (Crypto.BlsFpAdd.RISCV64.call_grants (add_call_grants ctx regs))
  obtain ⟨write, ret, stack⟩ := Crypto.BlsFpAdd.RISCV64.serial entry table boundL boundR
  let words := Crypto.BlsFpAdd.addResidues (readLimbs entry.mem (entry.reg 11#5)) (readLimbs entry.mem (entry.reg 12#5))
  have numeric : words.value = Site.norm.value (valueAt (layout c.cpu) s.mem) := by
    have result := Crypto.BlsFpAdd.residues_reference _ _ boundL boundR
    rw [Crypto.BlsFpAdd.reference, ofLE_words, ofLE_words, leftValue, rightValue] at result
    exact result
  have stored : FieldWrite entry.mem out.mem ((Slot.output 0).area (layout c.cpu)).base words := by
    change FieldWrite entry.mem (runDecoded addCode entry).mem _ words
    rw [write, show entry.reg 10#5 = _ from ptr.result]
    exact FieldWrite.of_store _ _ _ (slot_valid (valid_layout c) (.output 0) (by decide))
  have memory := field_step (site := .norm) (c := c) (s := s) (t := out) stored numeric
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) regs.memory)
  have preserve : Kept entry out := keeping_run (by decide +kernel)
  exact ⟨.append leading (.segment (i := .add) ctx Crypto.BlsFpAdd.RISCV64.sail_image run),
    finish_stage ready (ctx.advance run) regs stack ret preserve memory⟩

theorem negate_numeric (words : Words) (valid : words.value < modulus) :
    (negateWords words).value = (modulus - words.value) % modulus := by
  have ref := Crypto.BlsFpNeg.negateWords_reference words valid
  unfold Result at ref
  rw [← neg_mask_eq_reference words.bytes (by simpa only [Valid, ofLE_words] using valid),
    ofLE_words, ofLE_words] at ref
  by_cases zero : words.value = 0
  · simpa [zero] using ref
  · rw [if_neg zero] at ref
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ref

theorem negate_stage {base : Addr} {c : Invocation base} {s : CPU} (ready : Ready c .imag s)
    (valid : valueAt (layout c.cpu) s.mem (.temporary 48) < modulus) :
    let out := runDecoded negCode (entered .imag s)
    Native c s (negTrace s) out ∧ Stage c .imag s out := by
  let entry := entered .imag s
  let out := runDecoded negCode entry
  obtain ⟨leading, ctx, regs⟩ := start_site ready
  have src : entry.reg 11#5 = ((Slot.temporary 48).area (layout c.cpu)).base := by
    simpa [Site.sources] using regs.sources
  have dst : entry.reg 10#5 = ((Slot.output 48).area (layout c.cpu)).base := regs.dest
  have sameInput : (Crypto.BlsFpNeg.RISCV64.memoryWords entry (entry.reg 11#5)).value =
      valueAt (layout c.cpu) s.mem (.temporary 48) := by
    change (readLimbs entry.mem (entry.reg 11#5)).value = _
    rw [src, regs.memory]
    exact slot_value (.temporary 48) (by decide)
  have bound : (Crypto.BlsFpNeg.RISCV64.memoryWords entry (entry.reg 11#5)).value < modulus :=
    sameInput.symm ▸ valid
  have tableAddr : entry.pc + BitVec.ofNat 64 Crypto.BlsFpNeg.riscvModulusOffset = (poolArea base).base := by
    rw [show entry.pc = _ from regs.pc]
    exact (scalar_pool base).2.1
  have constants : Crypto.BlsFpNeg.RISCV64.memoryWords entry
      (entry.pc + BitVec.ofNat 64 Crypto.BlsFpNeg.riscvModulusOffset) = modulusWords := by
    change readLimbs entry.mem (entry.pc + BitVec.ofNat 64 Crypto.BlsFpNeg.riscvModulusOffset) = _
    rw [tableAddr]
    exact ctx.pool
  have output : (⟨entry.reg 10#5, 48⟩ : Region) = (Slot.output 48).area (layout c.cpu) := by rw [dst]; rfl
  have pool : (⟨entry.pc + BitVec.ofNat 64 Crypto.BlsFpNeg.riscvModulusOffset, 48⟩ : Region) =
      Crypto.HMACSHA256.regionSlice (poolArea base) 0 48 := by
    rw [tableAddr]
    exact congrArg (fun p => (⟨p, 48⟩ : Region)) (BitVec.add_zero _).symm
  have validPool : (Crypto.HMACSHA256.regionSlice (poolArea base) 0 48).Valid :=
    Crypto.HMACSHA256.regionSlice_valid _ _ _ c.pool.extent (by change 0 + 48 ≤ 56; decide)
  have separate : (Slot.area (layout c.cpu) (.output 48)).Disjoint
      (Crypto.HMACSHA256.regionSlice (poolArea base) 0 48) := by
    intro p ⟨a, b⟩
    have output := slot_inside (valid_layout c) (.output 48) (by decide) p a
    have table := Crypto.HMACSHA256.regionSlice_inside _ _ _ c.pool.extent
      (by change 0 + 48 ≤ 56; decide) p b
    exact c.separated p (.inl output) (.inr (.inl (.inr (.inr table))))
  have disjointTable : (⟨entry.reg 10#5, 48⟩ : Region).Disjoint
      ⟨entry.pc + BitVec.ofNat 64 Crypto.BlsFpNeg.riscvModulusOffset, 48⟩ := by
    rw [output, pool]
    exact separate
  obtain ⟨write, ret, _⟩ := Crypto.BlsFpNeg.RISCV64.serial entry constants bound
    (output.symm ▸ slot_valid (valid_layout c) (.output 48) (by decide))
    (pool.symm ▸ validPool) disjointTable
  have serial : out = Crypto.Poly1305.RISCV64.execute Crypto.BlsFpNeg.RISCV64.program entry :=
    run_core _ _
  have run : Replay (codeBytes .negate) (codeBase base .negate) entry (observations negCode entry) out :=
    fragment_replay Crypto.BlsFp2Neg.RISCV64.Coefficient.checked_image (by simpa using regs.pc)
      (ctx.mapped.encoded .negate) (ctx.mapped.grants c .negate)
      (Crypto.BlsFp2Neg.RISCV64.Coefficient.call_grants (neg_call_grants ctx regs))
  let answer := negateWords (Crypto.BlsFpNeg.RISCV64.memoryWords entry (entry.reg 11#5))
  have stored : FieldWrite entry.mem out.mem ((Slot.output 48).area (layout c.cpu)).base answer := by
    rw [serial, write, dst]
    exact FieldWrite.of_store _ _ _ (slot_valid (valid_layout c) (.output 48) (by decide))
  have numeric := negate_numeric _ bound
  rw [sameInput] at numeric
  have memory := field_step (site := .imag) (c := c) (s := s) (t := out) stored numeric
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) regs.memory)
  have preserved : Kept entry out := keeping_run (by decide +kernel)
  have stack : out.reg 2 = entry.reg 2 := run_keeps_register _ _ _ (by decide +kernel)
  have returns : out.pc = entry.reg 1 &&& ~~~(1#64) := (congrArg CPU.pc serial).trans ret
  exact ⟨.append leading (.segment (i := .negate) ctx Crypto.BlsFp2Neg.RISCV64.Coefficient.sail_image run),
    finish_stage ready (ctx.advance run) regs stack returns preserved memory⟩

end Crypto.BlsFp2Inverse.RISCV64
