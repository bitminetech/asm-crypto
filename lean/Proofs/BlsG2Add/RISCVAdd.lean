import Proofs.BlsG2Add.RISCVShortBounds
import Proofs.BlsFp2Add.RISCVEqual

set_option maxRecDepth 18000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem view_mem view_register view_read_coefficients default_view_read_words
  shifted_read restrict_reads restrict_writes)
open Crypto.BlsG2Double.RISCV64 (child_code)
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
    (ctx : Context c.cpu s) (i : Fin 11) (a b : Operand) (go : Located c.cpu s ⟨.add, i, a, b⟩)
    (aCan : reduced (operandValue (layout c.cpu) s.mem a)) (bCan : reduced (operandValue (layout c.cpu) s.mem b)) :
    let cpu := view (childScope c.cpu ⟨.add, i, a, b⟩) s
    Boundary cpu ∧ BlsFp2Add.RISCV64.Placed cpu cpu ∧ Permissions cpu cpu := by
  let site : Stage := ⟨.add, i, a, b⟩
  let v := childScope c.cpu site
  let cpu := view v s
  have dst : s.reg 10#5 = (workSlot (layout c.cpu) i).base := go.output
  have lhs : s.reg 11#5 = (operandRegion (layout c.cpu) a).base := go.first
  have rhs : s.reg 12#5 = (operandRegion (layout c.cpu) b).base := go.second (by simp [Stage.callee])
  have d : destination cpu = workSlot (layout c.cpu) i := by
    change fp2Region (s.reg 10#5) = _
    rw [dst]
    exact operand_pair (layout c.cpu) (.temporary i)
  have l : left cpu = operandRegion (layout c.cpu) a := by
    change fp2Region (s.reg 11#5) = _
    rw [lhs]
    exact operand_pair _ _
  have r : right cpu = operandRegion (layout c.cpu) b := by
    change fp2Region (s.reg 12#5) = _
    rw [rhs]
    exact operand_pair _ _
  have sp : BlsFp2Add.RISCV64.stack cpu = shortFrame c.cpu 112 := by
    change (⟨s.reg 2#5 - 112#64, 112⟩ : Region) = _
    exact short_frame (curr := s) go.stack 112 (by decide)
  have pc : s.pc = (anchor c.cpu .add).pc := go.pc
  have childPC : cpu.pc = (anchor c.cpu .add).pc := pc
  have poolAddr : BlsFp2Add.RISCV64.constants cpu = shortPool c.cpu := by
    change (⟨BlsFpAdd.RISCV64.constantAddr (s.pc + BitVec.ofInt 64 BlsFp2Add.riscvReferenceDelta), 48⟩ : Region) = _
    rw [pc]
    simp only [BlsFpAdd.RISCV64.constantAddr, shortPool, RISCV64.constants, doubleAnchor, BlsG2Double.RISCV64.constants, anchor, delta,
      BlsFp12Conjugate.slice, BitVec.add_zero, BitVec.add_assoc]
    rfl
  have img (j : BlsFp2Add.RISCV64.Image) : j.addr cpu = (RISCV64.Image.child (.addition j)).addr c.cpu := by
    cases j <;> simp only [RISCV64.Image.addr,BlsG2Double.RISCV64.Image.addr, BlsFp2Add.RISCV64.Image.addr, calleeAddr, childPC, child_location]
  have fitD := workSlot_valid (layout_valid c) i
  have fitL := operand_valid c a
  have fitR := operand_valid c b
  have fitS := short_valid c 112 (by decide) (by decide)
  have fitP : (shortPool c.cpu).Valid := slice_valid _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide)
  have heldS (p : Addr) (h : (shortFrame c.cpu 112).Contains p) :=
    short_inside c 112 (by decide) (by decide) p h
  have bound : BlsFp2Add.RISCV64.Boundary cpu := {
    even := by
      have atCaller : (Image.child (.addition .caller)).addr c.cpu = cpu.pc := (img .caller).symm
      rw [← atCaller]
      exact placed.even (.child (.addition .caller))
    linked := go.link
    dstValid := by rw [d]; exact fitD
    leftValid := by rw [l]; exact fitL
    rightValid := by rw [r]; exact fitR
    tableValid := by rw [poolAddr]; exact fitP
    stackValid := by rw [sp]; exact fitS
    stackLeft := by rw [sp, l]; exact fun p h => child_operand c a p ⟨heldS p h.1, h.2⟩
    stackRight := by rw [sp, r]; exact fun p h => child_operand c b p ⟨heldS p h.1, h.2⟩
    stackOutput := by rw [sp, d]; exact fun p h => child_operand c (.temporary i) p ⟨heldS p h.1, h.2⟩
    stackPool := by
      rw [sp, poolAddr]
      exact fun p h => c.stackPool p ⟨spill_inside c p (heldS p h.1), short_pool_inside c p h.2⟩
    dstPool := by
      rw [d, poolAddr]
      exact fun p h => c.stackPool p ⟨work_inside c p (workSlot_inside (layout_valid c) i p h.1),
        short_pool_inside c p h.2⟩
    aliasLeft := by rw [d, l]; exact operand_alias c i a
    aliasRight := by rw [d, r]; exact operand_alias c i b
    canonicalLeft := by
      rw [l]
      change (readFp2 (restrictMem v s.mem) ((operandRegion (layout c.cpu) a).base)).canonical
      rw [view_read_coefficients]
      exact aCan
    canonicalRight := by
      rw [r]
      change (readFp2 (restrictMem v s.mem) ((operandRegion (layout c.cpu) b).base)).canonical
      rw [view_read_coefficients]
      exact bCan
    modulus := by
      rw [poolAddr]
      change readWords (restrictMem v s.mem) ((Crypto.BlsG2Add.RISCV64.constants c.cpu).base + 0#64) = _
      rw [default_view_read_words, BitVec.add_zero]
      exact ctx.words
  }
  refine ⟨bound, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j; rw [img]; exact child_code (placed.image (.child (.addition j)))
  · intro j; rw [img]; exact child_executable c placed site (.child (.addition j))
  · intro j; rw [img]; exact placed.even (.child (.addition j))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [l]; exact restrict_reads fitL (operand_read c ctx a) (held_operand c site a)
    · rw [r]; exact restrict_reads fitR (operand_read c ctx b) (held_operand c site b)
    · rw [poolAddr]
      apply restrict_reads fitP
      · exact shifted_read (fun o h f => ctx.grants _ (c.readPool o h f)) 0 48
          (by decide) (by change 48 ≤ 56; decide)
      · intro p hp
        exact .inl (.inl (.inr (.inl (short_pool_inside c p hp))))
    · rw [d]
      exact restrict_writes fitD (operand_write c ctx i) (fun _ h => .inr h)
    · rw [sp]
      apply restrict_reads fitS (short_read c ctx 112 (by decide) (by decide))
      exact fun p h => .inr (.inl (heldS p h))
    · rw [sp]
      exact restrict_writes fitS (short_write c ctx 112 (by decide) (by decide)) (fun p h => .inl (heldS p h))

private theorem platform (s : CPU) (r : Reg) (held : r = 3#5 ∨ r = 4#5) :
    (BlsFp2Add.RISCV64.execute s).reg r = s.reg r := by
  unfold BlsFp2Add.RISCV64.execute afterLast lastCall afterFirst firstCall lowerSetup upperSetup
  have decoder i : (BlsFp2Add.RISCV64.callInstruction i).registerTarget = some 1#5 := by cases i <;> rfl
  have keep (i : Bool) (s : CPU) : (dispatch i s).reg r = s.reg r := by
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
    (placed : RISCV64.Placed c.cpu s) (ctx : Context c.cpu s) (i : Fin 11) (a b : Operand)
    (go : Located c.cpu s ⟨.add, i, a, b⟩)
    (aCan : reduced (operandValue (layout c.cpu) s.mem a)) (bCan : reduced (operandValue (layout c.cpu) s.mem b)) :
    ∃ out, Path c.cpu s (observation (view (childScope c.cpu ⟨.add, i, a, b⟩) s)) out ∧
      StageEffect (layout c.cpu) ⟨.add, i, a, b⟩ s.mem out.mem ∧
      out.pc = s.reg 1#5 ∧ out.reg 2#5 = (layout c.cpu).work ∧
      (∀ j : Fin 13, out.reg (frameSlot j.val).register = s.reg (frameSlot j.val).register) ∧
      (out.reg 3#5 = s.reg 3#5 ∧ out.reg 4#5 = s.reg 4#5) := by
  let scope := childScope c.cpu ⟨.add, i, a, b⟩
  let cpu := view scope s
  obtain ⟨bnd, mapping, granted⟩ := inputs c placed ctx i a b go aCan bCan
  have nested := BlsFp2Add.RISCV64.run bnd mapping granted
  have lift := lift_child (BlsG2Double.RISCV64.lift_addition (child := cpu) (go.pc.trans (child_location c.cpu .add).symm) nested)
  obtain ⟨out, path, same, frame⟩ := restore_path (scope := scope) lift s rfl
  have serial := BlsFp2Add.RISCV64.serial cpu bnd
  have regs (r : Reg) : (BlsFp2Add.RISCV64.execute cpu).reg r = out.reg r :=
    (congrArg (fun q : CPU => q.reg r) same).trans (view_register _ _ _)
  have pc := (congrArg CPU.pc same).symm.trans serial.pc
  refine ⟨out, path, ⟨?_, ?_⟩, pc, (regs _).symm.trans (serial.stack.trans go.stack),
    fun j => (regs _).symm.trans (serial.restored j),
    ⟨(regs _).symm.trans (platform cpu _ (.inl rfl)), (regs _).symm.trans (platform cpu _ (.inr rfl))⟩⟩
  · have words := serial_words cpu
    have dst : cpu.reg 10#5 = (workSlot (layout c.cpu) i).base := go.output
    have lhs : cpu.reg 11#5 = (operandRegion (layout c.cpu) a).base := go.first
    have rhs : cpu.reg 12#5 = (operandRegion (layout c.cpu) b).base := go.second (by simp [Stage.callee])
    have memory := serial.memory
    rw [congrArg CPU.mem same, view_mem] at memory
    rw [← memory] at words
    change readFp2 (restrictMem scope out.mem) (cpu.reg 10#5) = carried cpu at words
    rw [view_read_coefficients, dst] at words
    change (readFp2 out.mem ((workSlot (layout c.cpu) i).base)).values = _
    rw [words]
    have leftWords : readCoefficients cpu.mem (left cpu).base =
        readFp2 s.mem ((operandRegion (layout c.cpu) a).base) := by
      change readFp2 (restrictMem scope s.mem) (s.reg 11#5) = _
      rw [show s.reg 11#5 = _ from lhs, view_read_coefficients]
    have rightWords : readCoefficients cpu.mem (right cpu).base =
        readFp2 s.mem ((operandRegion (layout c.cpu) b).base) := by
      change readFp2 (restrictMem scope s.mem) (s.reg 12#5) = _
      rw [show s.reg 12#5 = _ from rhs, view_read_coefficients]
    have numeric : (carried cpu).values = BlsFp2Add.reference
        (readCoefficients cpu.mem (left cpu).base).bytes (readCoefficients cpu.mem (right cpu).base).bytes :=
      BlsFp2Add.coefficients_reference _ _ bnd.canonicalLeft bnd.canonicalRight
    rw [leftWords, rightWords] at numeric
    unfold BlsFp2Add.reference BlsFpAdd.reference at numeric
    simp only [BlsFp2Add.Coefficients.bytes, ofLE_words] at numeric
    exact numeric
  · intro p n1 n2
    exact frame p (fun seen => seen.elim n1 n2)

end Add

end Crypto.BlsG2Add.RISCV64
