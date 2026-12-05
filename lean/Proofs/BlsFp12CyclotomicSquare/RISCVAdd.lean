import Proofs.BlsFp12CyclotomicSquare.RISCVShortBounds
import Proofs.BlsFp2Add.RISCVEqual

namespace Crypto.BlsFp12CyclotomicSquare.RISCV64

open Crypto.BlsFp12CyclotomicSquare.ARM64 (Step decode2)
open Crypto.BlsFp12MulLine (multiply2_value add2_value subtract2_value twist2_value decoded_fp2)

open Crypto.BlsFp6Mul.RISCV64 (restrictMem view view_mem view_register restricted_read64)
open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (lowOutside original_words words_from_read)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.BlsFp12Conjugate (slice_valid)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_keeps_register)
open Crypto.Poly1305.RISCV64 (callerLeave)

namespace Add

open Crypto.BlsFp2Add.RISCV64 (Boundary Permissions destination left right
  calleeAddr resultMemory firstMemory reservedMemory carried readCoefficients observation dispatch
  lowerSetup upperSetup firstCall afterFirst lastCall afterLast leafCode)
open Crypto.BlsFpSub.RISCV64 (readLimbs)

private theorem serial_words (s : CPU) :
    readCoefficients (resultMemory s) (destination s).base = carried s := by
  let mem := resultMemory s
  let p := (destination s).base
  have lo : readWords mem p = (carried s).c0 := by
    have unchanged : readWords mem p = readWords (firstMemory s) p :=
      original_words (firstMemory s) (p + 48#64) p (carried s).c1 (lowOutside p)
    rw [unchanged]
    apply words_from_read
    intro i
    exact writeWords_word (reservedMemory s) p (nthWord (carried s).c0) 6 i.val i.isLt (by decide)
  have hi : readWords mem (p + 48#64) = (carried s).c1 := by
    apply words_from_read
    intro i
    exact writeWords_word (firstMemory s) (p + 48#64) (nthWord (carried s).c1) 6 i.val i.isLt (by decide)
  have h0 : readLimbs mem p = (carried s).c0 := lo
  have h1 : readLimbs mem (p + 48#64) = (carried s).c1 := hi
  generalize carried s = values at h0 h1 ⊢
  cases values
  simp [readCoefficients] at h0 h1 ⊢
  exact ⟨h0, h1⟩


set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem inputs {base : Addr} (c : Invocation base) {s : CPU} (placed : RISCV64.Placed c.cpu s)
    (ctx : Context c.cpu s) (result : Destination) (a b : Operand) (go : Located c.cpu s ⟨result, .add a b⟩)
    (aCan : (readFp2 s.mem (a.address (layout c.cpu))).canonical) (bCan : (readFp2 s.mem (b.address (layout c.cpu))).canonical) :
    let cpu := view (childScope c.cpu ⟨result, .add a b⟩) s
    Boundary cpu ∧ BlsFp2Add.RISCV64.Placed cpu cpu ∧ Permissions cpu cpu := by
  let site : Site := ⟨result, .add a b⟩
  let v := childScope c.cpu site
  let cpu := view v s
  have dst : s.reg 10#5 = result.address (layout c.cpu) := go.output
  have lhs : s.reg 11#5 = a.address (layout c.cpu) := go.first
  have rhs : s.reg 12#5 = b.address (layout c.cpu) := go.second b rfl
  have d : destination cpu = fp2Region (result.address (layout c.cpu)) := by
    change fp2Region (s.reg 10#5) = _
    rw [dst]
  have l : left cpu = fp2Region (a.address (layout c.cpu)) := by
    change fp2Region (s.reg 11#5) = _
    rw [lhs]
  have r : right cpu = fp2Region (b.address (layout c.cpu)) := by
    change fp2Region (s.reg 12#5) = _
    rw [rhs]
  have sp : BlsFp2Add.RISCV64.stack cpu = shortFrame c.cpu 112 := by
    change (⟨s.reg 2#5 - 112#64, 112⟩ : Region) = _
    exact short_frame (curr := s) go.stack 112 (by decide)
  have pc : s.pc = (anchor c.cpu .add).pc := go.pc
  have childPC : cpu.pc = (anchor c.cpu .add).pc := pc
  have poolAddr : BlsFp2Add.RISCV64.constants cpu = shortPool c.cpu := by
    change (⟨BlsFpAdd.RISCV64.constantAddr (s.pc + BitVec.ofInt 64 BlsFp2Add.riscvReferenceDelta), 48⟩ : Region) = _
    rw [short_pool_base, pc]
    simp only [BlsFpAdd.RISCV64.constantAddr, shortPool, RISCV64.constants, anchor, Callee.rvDelta,
      BlsFp12Conjugate.slice, BitVec.add_zero, BitVec.add_assoc]
    all_goals rfl
  have img (j : BlsFp2Add.RISCV64.Image) : j.addr cpu = (RISCV64.Image.addition j).addr c.cpu := by
    cases j <;> simp only [RISCV64.Image.addr, BlsFp2Add.RISCV64.Image.addr, calleeAddr, childPC]
  have fitD := result.valid (valid_layout c)
  have fitL := a.valid (valid_layout c)
  have fitR := b.valid (valid_layout c)
  have fitS := short_valid c 112 (by decide) (by decide)
  have fitP : (shortPool c.cpu).Valid := slice_valid _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide)
  have heldS (p : Addr) (h : (shortFrame c.cpu 112).Contains p) :=
    short_inside c 112 (by decide) (by decide) p h
  have bound : BlsFp2Add.RISCV64.Boundary cpu := {
    even := by rw [childPC]; exact placed.even (.addition .caller)
    linked := go.link
    dstValid := by rw [d]; exact fitD
    leftValid := by rw [l]; exact fitL
    rightValid := by rw [r]; exact fitR
    tableValid := by rw [poolAddr]; exact fitP
    stackValid := by rw [sp]; exact fitS
    stackLeft := by rw [sp, l]; exact fun p h => child_operand c a p ⟨heldS p h.1, h.2⟩
    stackRight := by rw [sp, r]; exact fun p h => child_operand c b p ⟨heldS p h.1, h.2⟩
    stackOutput := by rw [sp, d]; exact fun p h => child_destination c result p ⟨heldS p h.1, h.2⟩
    stackPool := by
      rw [sp, poolAddr]
      exact fun p h => c.stackPool p ⟨child_inside c p (heldS p h.1), short_pool_inside c p h.2⟩
    dstPool := by
      rw [d, poolAddr]
      intro p h
      exact (output_held c result p h.1).elim
        (fun stk => c.stackPool p ⟨stk, short_pool_inside c p h.2⟩)
        (fun buffer => c.resultPool p ⟨buffer, short_pool_inside c p h.2⟩)
    aliasLeft := by rw [d, l]; exact operand_alias c result a
    aliasRight := by rw [d, r]; exact operand_alias c result b
    canonicalLeft := by
      rw [l]
      change (readFp2 (restrictMem v s.mem) (a.address (layout c.cpu))).canonical
      rw [view_read_coefficients]
      exact aCan
    canonicalRight := by
      rw [r]
      change (readFp2 (restrictMem v s.mem) (b.address (layout c.cpu))).canonical
      rw [view_read_coefficients]
      exact bCan
    modulus := by
      rw [poolAddr]
      change readWords (restrictMem v s.mem) ((Crypto.BlsFp12CyclotomicSquare.RISCV64.constants c.cpu).base + 0#64) = _
      rw [default_view_read_words, BitVec.add_zero]
      exact ctx.modulus
  }
  refine ⟨bound, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j; rw [img]; exact child_code (placed.image (.addition j))
  · intro j; rw [img]; exact child_executable c placed site (.addition j)
  · intro j; rw [img]; exact placed.even (.addition j)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [l]; exact restrict_reads fitL (operand_read c ctx a) (held_operand c site a)
    · rw [r]; exact restrict_reads fitR (operand_read c ctx b) (held_operand c site b)
    · rw [poolAddr]
      apply restrict_reads fitP
      · exact shifted_read (fun o h f => ctx.grants _ (c.grantsPool o h f)) 0 48
          (by decide) (by change 48 ≤ 56; decide)
      · intro p hp
        exact .inl (.inl (.inr (.inl (short_pool_inside c p hp))))
    · rw [d]
      exact restrict_writes fitD (operand_write c ctx result) (fun _ h => .inr h)
    · rw [sp]
      apply restrict_reads fitS (short_read c ctx 112 (by decide) (by decide))
      exact fun p h => .inr (.inl (heldS p h))
    · rw [sp]
      exact restrict_writes fitS (short_write c ctx 112 (by decide) (by decide)) (fun p h => .inl (heldS p h))

private theorem platform (s : CPU) (r : Reg) (held : r = 3#5 ∨ r = 4#5) :
    (BlsFp2Add.RISCV64.execute s).reg r = s.reg r := by
  unfold BlsFp2Add.RISCV64.execute afterLast lastCall afterFirst firstCall lowerSetup upperSetup
  have decoder i : (BlsFp2Add.RISCV64.callInstruction i).registerTarget = some 1#5 := by cases i <;> rfl
  have keep (i : Bool) (s : CPU) : (BlsFp2Add.RISCV64.dispatch i s).reg r = s.reg r := by
    apply Op.keeps_register
    rw [decoder]
    rcases held with rfl | rfl <;> decide
  have leaf (s : CPU) : (runDecoded leafCode s).reg r = s.reg r := by
    apply run_keeps_register
    rcases held with rfl | rfl <;> decide +kernel
  rw [run_keeps_register (r := r) (code := (callerLeave 0).map Op.core)
    (outside := by rcases held with rfl | rfl <;> decide +kernel), leaf, keep]
  rw [run_keeps_register (r := r) (code := (BlsFp2Add.RISCV64.args true).map Op.core)
    (outside := by rcases held with rfl | rfl <;> decide +kernel), leaf, keep]
  exact run_keeps_register _ _ _ (by rcases held with rfl | rfl <;> decide +kernel)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem execute {base : Addr} (c : Invocation base) {s : CPU}
    (placed : RISCV64.Placed c.cpu s) (ctx : Context c.cpu s) (result : Destination) (a b : Operand)
    (go : Located c.cpu s ⟨result, .add a b⟩)
    (aCan : (readFp2 s.mem (a.address (layout c.cpu))).canonical) (bCan : (readFp2 s.mem (b.address (layout c.cpu))).canonical) :
    ∃ out, Path c.cpu s (observation (view (childScope c.cpu ⟨result, .add a b⟩) s)) out ∧
      Step (layout c.cpu) ⟨result, .add a b⟩ s.mem out.mem ∧
      out.pc = s.reg 1#5 ∧ out.reg 2#5 = (layout c.cpu).work ∧
      (∀ j : Fin 13, out.reg (frameSlot j.val).register = s.reg (frameSlot j.val).register) ∧
      (out.reg 3#5 = s.reg 3#5 ∧ out.reg 4#5 = s.reg 4#5) ∧
      Boundary (view (childScope c.cpu ⟨result, .add a b⟩) s) := by
  let scope := childScope c.cpu ⟨result, .add a b⟩
  let cpu := view scope s
  obtain ⟨bnd, mapping, granted⟩ := inputs c placed ctx result a b go aCan bCan
  have nested := BlsFp2Add.RISCV64.run bnd mapping granted
  have lift := lift_addition (show cpu.pc = (anchor c.cpu .add).pc from go.pc) nested
  obtain ⟨out, path, same, frame⟩ := restore_path (scope := scope) lift s rfl
  have serial := BlsFp2Add.RISCV64.serial cpu bnd
  have regs (r : Reg) : (BlsFp2Add.RISCV64.execute cpu).reg r = out.reg r :=
    (congrArg (fun q : CPU => q.reg r) same).trans (view_register _ _ _)
  have pc := (congrArg CPU.pc same).symm.trans serial.pc
  refine ⟨out, path, ⟨?_, ?_⟩, pc, (regs _).symm.trans (serial.stack.trans go.stack),
    fun j => (regs _).symm.trans (serial.restored j),
    ⟨(regs _).symm.trans (platform cpu _ (.inl rfl)), (regs _).symm.trans (platform cpu _ (.inr rfl))⟩, bnd⟩
  · refine ⟨read2 (layout c.cpu) s.mem a + read2 (layout c.cpu) s.mem b, ?_, ?_⟩
    · cases a <;> cases b <;> rfl
    · have words := serial_words cpu
      have dst : cpu.reg 10#5 = result.address (layout c.cpu) := go.output
      have lhs : cpu.reg 11#5 = a.address (layout c.cpu) := go.first
      have rhs : cpu.reg 12#5 = b.address (layout c.cpu) := go.second b rfl
      have memory := serial.memory
      rw [congrArg CPU.mem same, view_mem] at memory
      rw [← memory] at words
      change readFp2 (restrictMem scope out.mem) (cpu.reg 10#5) = carried cpu at words
      rw [view_read_coefficients, dst] at words
      change (readFp2 out.mem (result.address (layout c.cpu))).values = _
      rw [words]
      have leftWords : readCoefficients cpu.mem (left cpu).base =
          readFp2 s.mem (a.address (layout c.cpu)) := by
        change readFp2 (restrictMem scope s.mem) (s.reg 11#5) = _
        rw [show s.reg 11#5 = _ from lhs, view_read_coefficients]
      have rightWords : readCoefficients cpu.mem (right cpu).base =
          readFp2 s.mem (b.address (layout c.cpu)) := by
        change readFp2 (restrictMem scope s.mem) (s.reg 12#5) = _
        rw [show s.reg 12#5 = _ from rhs, view_read_coefficients]
      have numeric : (carried cpu).values = BlsFp2Add.reference
          (readCoefficients cpu.mem (left cpu).base).bytes (readCoefficients cpu.mem (right cpu).base).bytes :=
        BlsFp2Add.coefficients_reference _ _ bnd.canonicalLeft bnd.canonicalRight
      rw [leftWords, rightWords] at numeric
      exact numeric.trans (add2_value _ _ aCan bCan).symm
  · intro p n1 n2
    exact frame p (fun seen => seen.elim n1 n2)

end Add

end Crypto.BlsFp12CyclotomicSquare.RISCV64
