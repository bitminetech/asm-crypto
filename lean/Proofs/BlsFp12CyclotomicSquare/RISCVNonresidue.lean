import Proofs.BlsFp12CyclotomicSquare.RISCVShortBounds
import Proofs.BlsFp2MulNr.RISCVEqual

namespace Crypto.BlsFp12CyclotomicSquare.RISCV64

open Crypto.BlsFp12CyclotomicSquare.ARM64 (Step decode2)
open Crypto.BlsFp12MulLine (multiply2_value add2_value subtract2_value twist2_value decoded_fp2)

open Crypto.BlsFp6Mul.RISCV64 (restrictMem view view_mem view_register restricted_read64)
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice_valid)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_keeps_register)
open Crypto.Poly1305.RISCV64 (callerLeave)

namespace Nonresidue

open BlsFp2MulNr.RISCV64 (Boundary Permissions observation destination left input output readCoefficients
  afterCopy atCopy copyStart afterAdd addEntry additionCall addArgs beforeAdd afterSub
  subEntry subtractCall subArgs beforeSub)
open BlsFp12Conjugate.RISCV64 (runCopy copyLoop)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6500000 in
theorem inputs {base : Addr} (c : Invocation base) {s : CPU} (placed : RISCV64.Placed c.cpu s)
    (ctx : Context c.cpu s) (result : Destination) (a : Operand) (go : Located c.cpu s ⟨result, .nonresidue a⟩)
    (aCan : (readFp2 s.mem (a.address (layout c.cpu))).canonical) :
    let cpu := view (childScope c.cpu ⟨result, .nonresidue a⟩) s
    Boundary cpu ∧ BlsFp2MulNr.RISCV64.Placed cpu cpu ∧ Permissions cpu cpu := by
  let site : Site := ⟨result, .nonresidue a⟩
  let v := childScope c.cpu site
  let cpu := view v s
  have dst : s.reg 10#5 = result.address (layout c.cpu) := go.output
  have src : s.reg 11#5 = a.address (layout c.cpu) := go.first
  have d : destination cpu = fp2Region (result.address (layout c.cpu)) := by
    change fp2Region (s.reg 10#5) = _
    rw [dst]
  have l : left cpu = fp2Region (a.address (layout c.cpu)) := by
    change fp2Region (s.reg 11#5) = _
    rw [src]
  have sp : BlsFp2MulNr.RISCV64.stack cpu = shortFrame c.cpu 160 := by
    change (⟨s.reg 2#5 - 160#64, 160⟩ : Region) = _
    exact short_frame (curr := s) go.stack 160 (by decide)
  have pc : cpu.pc = (anchor c.cpu .nonresidue).pc := go.pc
  have poolAddr : BlsFp2MulNr.RISCV64.constants cpu = shortPool c.cpu := by
    unfold BlsFp2MulNr.RISCV64.constants
    rw [short_pool_base, pc]
    simp only [BlsFp2MulNr.RISCV64.CallSite.callee, BlsFp2MulNr.RISCV64.CallSite.delta, BlsFp2MulNr.riscvSubDelta,
      BlsFpSub.riscvModulusOffset, anchor, Callee.rvDelta, riscvNrDelta, shortPool, RISCV64.constants,
      BlsFp12Conjugate.slice, BitVec.add_zero, BitVec.add_assoc]
    all_goals rfl
  have img (j : BlsFp2MulNr.RISCV64.Image) : j.addr cpu = (RISCV64.Image.nonresidue j).addr c.cpu := by
    cases j <;> simp only [RISCV64.Image.addr, BlsFp2MulNr.RISCV64.Image.addr, pc]
  have fitD := result.valid (valid_layout c)
  have fitL := a.valid (valid_layout c)
  have fitS := short_valid c 160 (by decide) (by decide)
  have fitP : (shortPool c.cpu).Valid := slice_valid _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide)
  have heldS (p : Addr) (h : (shortFrame c.cpu 160).Contains p) :=
    short_inside c 160 (by decide) (by decide) p h
  have bound : Boundary cpu := {
    evenPC := by rw [pc]; exact placed.even (.nonresidue .wrapper)
    evenReturn := go.link
    stackValid := by rw [sp]; exact fitS
    sourceValid := by rw [l]; exact fitL
    resultValid := by rw [d]; exact fitD
    tableValid := by rw [poolAddr]; exact fitP
    stackSource := by rw [sp, l]; exact fun p h => child_operand c a p ⟨heldS p h.1, h.2⟩
    stackResult := by rw [sp, d]; exact fun p h => child_destination c result p ⟨heldS p h.1, h.2⟩
    stackTable := by
      rw [sp, poolAddr]
      exact fun p h => c.stackPool p ⟨child_inside c p (heldS p h.1), short_pool_inside c p h.2⟩
    resultTable := by
      rw [d, poolAddr]
      intro p h
      exact (output_held c result p h.1).elim
        (fun stk => c.stackPool p ⟨stk, short_pool_inside c p h.2⟩)
        (fun buffer => c.resultPool p ⟨buffer, short_pool_inside c p h.2⟩)
    canonical := by
      change (readFp2 (restrictMem v s.mem) (s.reg 11#5)).canonical
      rw [src, view_read_coefficients]
      exact aCan
    modulus := by
      rw [poolAddr]
      change readWords (restrictMem v s.mem) ((RISCV64.constants c.cpu).base + 0#64) = _
      rw [default_view_read_words, BitVec.add_zero]
      exact ctx.modulus
  }
  refine ⟨bound, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j; rw [img]; exact child_code (placed.image (.nonresidue j))
  · intro j; rw [img]; exact child_executable c placed site (.nonresidue j)
  · intro j; rw [img]; exact placed.even (.nonresidue j)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [l]; exact restrict_reads fitL (operand_read c ctx a) (held_operand c site a)
    · rw [poolAddr]
      apply restrict_reads fitP
      · exact shifted_read (fun o h f => ctx.grants _ (c.grantsPool o h f)) 0 48
          (by decide) (by change 48 ≤ 56; decide)
      · intro p hp
        exact .inl (.inl (.inr (.inl (short_pool_inside c p hp))))
    · rw [d]; exact restrict_writes fitD (operand_write c ctx result) (fun _ h => .inr h)
    · rw [sp]
      apply restrict_reads fitS (short_read c ctx 160 (by decide) (by decide))
      exact fun p h => .inr (.inl (heldS p h))
    · rw [sp]
      exact restrict_writes fitS (short_write c ctx 160 (by decide) (by decide)) (fun p h => .inl (heldS p h))

set_option maxRecDepth 20000 in
private theorem platform (s : CPU) (r : Reg) (held : r = 3#5 ∨ r = 4#5) :
    (BlsFp2MulNr.RISCV64.complete s).reg r = s.reg r := by
  have copyKeeps (n : Nat) (q : CPU) : (runCopy q n).reg r = q.reg r := by
    induction n generalizing q with
    | zero => rfl
    | succ _ ih =>
      rw [runCopy]
      refine (run_keeps_register _ _ _ ?_).trans (ih q)
      rcases held with rfl | rfl <;> decide +kernel
  unfold BlsFp2MulNr.RISCV64.complete afterCopy atCopy afterAdd addEntry addArgs afterSub subEntry subArgs
  rw [run_keeps_register (r := r) (code := (callerLeave 48).map Op.core)
    (outside := by rcases held with rfl | rfl <;> decide +kernel), copyKeeps]
  rw [run_keeps_register (r := r) (code := copyStart) (outside := by rcases held with rfl | rfl <;> decide +kernel),
    run_keeps_register (r := r) (code := BlsFpAdd.RISCV64.code)
      (outside := by rcases held with rfl | rfl <;> decide +kernel)]
  have nrKeep (q : CPU) : (additionCall.step q).reg r = q.reg r := by
    apply Op.keeps_register
    rcases held with rfl | rfl <;> decide
  have subKeep (q : CPU) : (subtractCall.step q).reg r = q.reg r := by
    apply Op.keeps_register
    rcases held with rfl | rfl <;> decide
  rw [nrKeep, run_keeps_register (r := r) (code := beforeAdd)
    (outside := by rcases held with rfl | rfl <;> decide +kernel),
    run_keeps_register (r := r) (code := BlsFpSub.RISCV64.code)
      (outside := by rcases held with rfl | rfl <;> decide +kernel), subKeep]
  exact run_keeps_register _ _ _ (by rcases held with rfl | rfl <;> decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 6500000 in
theorem execute {base : Addr} (c : Invocation base) {s : CPU}
    (placed : RISCV64.Placed c.cpu s) (ctx : Context c.cpu s) (result : Destination) (a : Operand)
    (go : Located c.cpu s ⟨result, .nonresidue a⟩) (aCan : (readFp2 s.mem (a.address (layout c.cpu))).canonical) :
    ∃ out, Path c.cpu s (observation (view (childScope c.cpu ⟨result, .nonresidue a⟩) s)) out ∧
      Step (layout c.cpu) ⟨result, .nonresidue a⟩ s.mem out.mem ∧
      out.pc = s.reg 1#5 ∧ out.reg 2#5 = (layout c.cpu).work ∧
      (∀ j : Fin 13, out.reg (frameSlot j.val).register = s.reg (frameSlot j.val).register) ∧
      (out.reg 3#5 = s.reg 3#5 ∧ out.reg 4#5 = s.reg 4#5) ∧
      Boundary (view (childScope c.cpu ⟨result, .nonresidue a⟩) s) := by
  let scope := childScope c.cpu ⟨result, .nonresidue a⟩
  let cpu := view scope s
  obtain ⟨bnd, mapping, granted⟩ := inputs c placed ctx result a go aCan
  have nested := BlsFp2MulNr.RISCV64.run cpu bnd mapping granted
  have lift := lift_nonresidue (show cpu.pc = (anchor c.cpu .nonresidue).pc from go.pc) nested
  obtain ⟨out, path, same, frame⟩ := restore_path (scope := scope) lift s rfl
  have add := BlsFp2MulNr.RISCV64.add_effect cpu bnd (BlsFp2MulNr.RISCV64.subtract_effect cpu bnd)
  have copied := BlsFp2MulNr.RISCV64.copy_effect cpu bnd (BlsFp2MulNr.RISCV64.ready_copy cpu add)
  have serial := BlsFp2MulNr.RISCV64.serial_abi cpu bnd add copied
  have regs (r : Reg) : (BlsFp2MulNr.RISCV64.complete cpu).reg r = out.reg r :=
    (congrArg (fun q : CPU => q.reg r) same).trans (view_register _ _ _)
  have pc := (congrArg CPU.pc same).symm.trans serial.returns
  refine ⟨out, path, ⟨?_, ?_⟩, pc, (regs _).symm.trans (serial.stack.trans go.stack),
    fun j => (regs _).symm.trans (serial.saved j),
    ⟨(regs _).symm.trans (platform cpu _ (.inl rfl)), (regs _).symm.trans (platform cpu _ (.inr rfl))⟩, bnd⟩
  · refine ⟨(read2 (layout c.cpu) s.mem a).mulByOnePlusI, ?_, ?_⟩
    · cases a <;> rfl
    · have words := BlsFp2MulNr.RISCV64.result_words cpu bnd add copied
      have memory := serial.memory
      rw [congrArg CPU.mem same, view_mem] at memory
      rw [← memory] at words
      change readFp2 (restrictMem scope out.mem) (cpu.reg 10#5) = _ at words
      rw [view_read_coefficients, show cpu.reg 10#5 = result.address (layout c.cpu) from go.output] at words
      change (readFp2 out.mem (result.address (layout c.cpu))).values = _
      rw [words]
      have numeric := BlsFp2MulNr.coefficients_reference _ bnd.canonical
      have source : input cpu = a.address (layout c.cpu) := go.first
      have wordsIn : readCoefficients cpu.mem (input cpu) = readFp2 s.mem (a.address (layout c.cpu)) := by
        change readFp2 (restrictMem scope s.mem) (s.reg 11#5) = _
        rw [show s.reg 11#5 = _ from source, view_read_coefficients]
      change (BlsFp2MulNr.multiplyNonresidue (readCoefficients cpu.mem (input cpu))).values =
        BlsFp2MulNr.reference (readCoefficients cpu.mem (input cpu)).bytes at numeric
      rw [wordsIn] at numeric ⊢
      exact numeric.trans (twist2_value _ aCan).symm
  · intro p n1 n2
    exact frame p (fun seen => seen.elim n1 n2)

end Nonresidue
end Crypto.BlsFp12CyclotomicSquare.RISCV64
