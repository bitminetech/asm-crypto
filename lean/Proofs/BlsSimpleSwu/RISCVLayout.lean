import Proofs.BlsSimpleSwu.RISCVStart

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access reg_put)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_subset stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

variable {base : Addr} {s t : CPU} {c : Invocation base} {site : CallSite}

structure Entered (site : CallSite) (base : Addr) (s u : CPU) : Prop where
  pc : u.pc = site.destination base
  link : u.reg 1#5 = base + BitVec.ofNat 64 (site.offset + 4)
  first : u.reg 10#5 = site.first s
  second : u.reg 11#5 = site.second s
  third : u.reg 12#5 = site.third s
  stack : u.reg 2#5 = s.reg 2#5
  output : u.reg 9#5 = s.reg 9#5
  input : u.reg 18#5 = s.reg 18#5
  table : u.reg 19#5 = s.reg 19#5
  memory : u.mem = s.mem

theorem entered_effect (site : CallSite) (base : Addr) (s : CPU) :
    Entered site base s (entered site base s) := by
  have h := prepare_effect site s
  have project (r : BitVec 5) : (entered site base s).reg r =
      ((Crypto.BlsFp2Sgn0.RISCV64.execute site.arguments s).put 1#5
        (base + BitVec.ofNat 64 (site.offset + 4))).reg r := rfl
  refine ⟨by cases site <;> rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.memory⟩ <;>
    simp (config := {decide := true}) [project, reg_put, h.first, h.second, h.third, h.stack,
      h.output, h.input, h.table]

theorem entered_context (site : CallSite) (ctx : Context c.cpu s) :
    Context c.cpu (entered site base s) := by
  have mem : (entered site base s).mem = s.mem := (prepare_effect site s).memory
  constructor
  · rw [mem]; exact ctx.permissions
  · rw [mem]; exact ctx.read
  · rw [mem]; exact ctx.shared

theorem aligned_return (c : Invocation base) (site : CallSite) :
    (base + BitVec.ofNat 64 (site.offset + 4)).toNat % 2 = 0 := by
  have a : c.cpu.pc.toNat % 2 = 0 := c.alignedCode .wrapper
  rw [c.pc] at a
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, a]
  cases site <;> decide

theorem working_aligned (c : Invocation base) : (workingStack c.cpu).toNat % 16 = 0 :=
  stackRegion_aligned _ 992 c.stackAligned (by decide) (by have := c.stackAvailable; omega)

theorem stack_address_aligned (c : Invocation base) (delta : Addr) (ok : delta.toNat % 8 = 0) :
    (workingStack c.cpu + delta).toNat % 8 = 0 := by
  have a := working_aligned c
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, ok]
  omega

theorem child_inside (c : Invocation base) (n : Nat) (bound : n ≤ 1552) {p : Addr}
    (h : (childArea c.cpu n).Contains p) : (layout c.cpu).child.Contains p :=
  regionSlice_subset (frame c.cpu) (1552 - n) n 0 1552 (frame_valid c.toResources) (by omega) (by omega)
    (by change 0 + 1552 ≤ 2544; decide) p h

theorem work_member (c : Invocation base) (i : Fin 9) {p : Addr}
    (h : ((Operand.work i).region (layout c.cpu)).Contains p) : (workArea c.cpu).Contains p := by
  rw [← work_region]
  exact work_inside (layout_valid c.toResources) i h

theorem slot_inside (c : Invocation base) (i : Fin 9) {p : Addr}
    (h : ((Operand.work i).region (layout c.cpu)).Contains p) : (frame c.cpu).Contains p :=
  local_inside c.toResources 1552 880 (by decide) (work_member c i h)

theorem operand_read (c : Invocation base) (ctx : Context c.cpu s) (op : Operand) (p : Addr)
    (h : (op.region (layout c.cpu)).Contains p) : s.mem.canRead p 1 = true := by
  apply ctx.read
  cases op with
  | input => exact c.readInput p h
  | coeff i => exact c.readLiteral .table p (coeff_inside (layout_valid c.toResources) i h)
  | work i => exact c.readFrame p (slot_inside c i h)

theorem operand_aligned (c : Invocation base) (op : Operand) :
    (op.addr (layout c.cpu)).toNat % 8 = 0 := by
  cases op with
  | input => exact c.inputWindow.aligned
  | work i =>
    apply stack_address_aligned c (BitVec.ofNat 64 (96 * i.val))
    fin_cases i <;> decide
  | coeff i =>
    change ((literalArea c.cpu .table).base + BitVec.ofNat 64 (96 * i.val)).toNat % 8 = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod,
      (c.literals .table).aligned]
    fin_cases i <;> decide

theorem words_of_same_cells {m n : Arm64.Memory} (area : Region) (valid : area.Valid) (fits : 48 ≤ area.bytes)
    (same : ∀ p, area.Contains p → m.cells p = n.cells p) :
    readWords m area.base = readWords n area.base := by
  have word (offset : Nat) (size : offset + 8 ≤ 48) :
      m.read64 (area.base + BitVec.ofNat 64 offset) = n.read64 (area.base + BitVec.ofNat 64 offset) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (caller_region_contains_offset area valid _ (by have bound := i.isLt; omega))
  have first := word 0 (by decide)
  simp only [BitVec.add_zero] at first
  change (Crypto.BlsFpNeg.Words.mk (m.read64 area.base) (m.read64 (area.base + 8#64))
    (m.read64 (area.base + 16#64)) (m.read64 (area.base + 24#64))
    (m.read64 (area.base + 32#64)) (m.read64 (area.base + 40#64))) = _
  unfold readWords
  rw [first, word 8 (by decide), word 16 (by decide), word 24 (by decide), word 32 (by decide),
    word 40 (by decide)]
  rfl

theorem word_of_same_cells {m n : Arm64.Memory} (area : Region) (valid : area.Valid) (off : Nat)
    (fits : off + 8 ≤ area.bytes) (same : ∀ p, area.Contains p → m.cells p = n.cells p) :
    m.read64 (area.base + BitVec.ofNat 64 off) = n.read64 (area.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same _ (caller_region_contains_offset area valid _ (by have bound := i.isLt; omega))

theorem Context.literal_words {base : Addr} {s : CPU}
    (c : Invocation base) (ctx : Context c.cpu s) (kind : Literal)
    (fits : 48 ≤ (literalArea c.cpu kind).bytes) :
    readWords s.mem (literalArea c.cpu kind).base = readWords c.cpu.mem (literalArea c.cpu kind).base :=
  words_of_same_cells _ ((c.literals kind).extent) fits (fun p held => ctx.shared p (.inr (.inr ⟨kind, held⟩)))

theorem Context.literal_word {base : Addr} {s : CPU}
    (c : Invocation base) (ctx : Context c.cpu s) (kind : Literal) (off : Nat)
    (fits : off + 8 ≤ (literalArea c.cpu kind).bytes) :
    s.mem.read64 ((literalArea c.cpu kind).base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 ((literalArea c.cpu kind).base + BitVec.ofNat 64 off) :=
  word_of_same_cells _ ((c.literals kind).extent) off fits (fun p held => ctx.shared p (.inr (.inr ⟨kind, held⟩)))

theorem nonsaved (c : Invocation base) (off len : Nat) (fits : off + len ≤ 2432) {p : Addr}
    (held : (regionSlice (Crypto.BlsSimpleSwu.RISCV64.frame c.cpu) off len).Contains p) :
    (regionSlice (Crypto.BlsSimpleSwu.RISCV64.frame c.cpu) 0 2432).Contains p := by
  exact Crypto.HMACSHA256.regionSlice_subset _ off len 0 2432 (frame_valid c.toResources)
    (Nat.zero_le _) fits (by change 0 + 2432 ≤ 2544; decide) p held

theorem read_pair_same {m n : Arm64.Memory} {addr : Addr}
    (ok : (Region.mk addr 96).Valid)
    (same : ∀ p, (Region.mk addr 96).Contains p → m.cells p = n.cells p) :
    readFp2 m addr = readFp2 n addr := by
  let area := Region.mk addr 96
  have low := words_of_same_cells area ok (by change 48 ≤ 96; decide) same
  have high := words_of_same_cells (regionSlice area 48 48)
    (Crypto.HMACSHA256.regionSlice_valid area 48 48 ok (by change 48 + 48 ≤ 96; decide)) (Nat.le_refl 48)
    (fun p here => same p (Crypto.HMACSHA256.regionSlice_inside area 48 48 ok (by change 48 + 48 ≤ 96; decide) p here))
  exact congrArg₂ BlsFp2Add.Coefficients.mk low high

theorem parameter_read (c : Invocation base) (ctx : Context c.cpu s) :
    read (layout c.cpu) s.mem .input = parameter c.cpu := by
  exact congrArg BlsFp2Add.Coefficients.values (read_pair_same c.inputWindow.extent
    (fun p inside => ctx.shared p (.inl inside)))

#print axioms entered_effect
#print axioms entered_context
#print axioms aligned_return
#print axioms working_aligned
#print axioms stack_address_aligned
#print axioms child_inside
#print axioms work_member
#print axioms slot_inside
#print axioms operand_read
#print axioms operand_aligned
#print axioms words_of_same_cells
#print axioms word_of_same_cells
#print axioms Context.literal_words
#print axioms Context.literal_word
#print axioms nonsaved
#print axioms read_pair_same
#print axioms parameter_read

end Crypto.BlsSimpleSwu.RISCV64
