import Proofs.BlsFp6Inverse.RISCVShortBounds
import Proofs.BlsFp2Add.RISCVEqual

namespace Crypto.BlsFp6Inverse.RISCV64.Add

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.BlsFp2Add.RISCV64 (Boundary Permissions destination left right
  calleeAddr resultMemory firstMemory reservedMemory carried readCoefficients observation dispatch
  firstCall afterFirst lastCall afterLast leafCode)
open Crypto.BlsFp2Add.RISCV64 (lowerSetup upperSetup)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (lowOutside original_words words_from_read)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_keeps_register)
open Crypto.Poly1305.RISCV64 (callerLeave)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrict_reads restrict_writes
  view_read_coefficients view_register view_mem default_view_read_words)

private theorem pool_eq {origin s : CPU} {i : Fin 8} {a b : Operand} {off : Nat}
    (entry : Entered origin s ⟨i, .add a b⟩ off) :
    Crypto.BlsFp2Add.RISCV64.constants s = shortPool origin := by
  have pc := entry.pc
  change s.pc = origin.pc + BitVec.ofInt 64 riscvAddDelta at pc
  unfold Crypto.BlsFp2Add.RISCV64.constants
  change Region.mk (Crypto.BlsFpAdd.RISCV64.constantAddr (calleeAddr s)) 48 = shortPool origin
  unfold Crypto.BlsFpAdd.RISCV64.constantAddr calleeAddr
    shortPool Crypto.HMACSHA256.regionSlice Crypto.BlsFp2Inverse.RISCV64.poolArea
    inverseBase anchor Crypto.BlsFpInverse.RISCV64.poolArea Crypto.BlsFp2Inverse.RISCV64.inverseAt
    Crypto.BlsFpInverse.RISCV64.powAt Crypto.BlsFpPow.RISCV64.poolArea Crypto.BlsFpPow.RISCV64.calleeBase
  rw [pc]
  simp only [BitVec.add_zero]
  apply congrArg (fun p => Region.mk p 48)
  simp only [BitVec.add_assoc]
  rfl

set_option maxRecDepth 17000 in
set_option maxHeartbeats 7000000 in
theorem inputs {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (i : Fin 8) (a b : Operand) {off : Nat} (entry : Entered c.cpu s ⟨i, .add a b⟩ off)
    (even : off % 2 = 0) (sa : a.group ≠ .result) (sb : b.group ≠ .result)
    (ca : reduced (read (layout c.cpu) s.mem a)) (cb : reduced (read (layout c.cpu) s.mem b)) :
    let cpu := view (childScope c.cpu i 112 [a,b]) s
    Boundary cpu ∧ Crypto.BlsFp2Add.RISCV64.Placed cpu cpu ∧ Permissions cpu cpu := by
  let v := childScope c.cpu i 112 [a,b]
  let cpu := view v s
  let result := Operand.work i
  have dst := entry.argument0 result rfl
  have lhs := entry.argument1 a rfl
  have rhs := entry.argument2 b rfl
  have d : destination cpu = result.region (layout c.cpu) := by
    change (⟨s.reg 10#5, 96⟩ : Region) = _
    rw [dst]
    rfl
  have l : left cpu = a.region (layout c.cpu) := by
    change (⟨s.reg 11#5, 96⟩ : Region) = _
    rw [lhs]
    rfl
  have r : right cpu = b.region (layout c.cpu) := by
    change (⟨s.reg 12#5, 96⟩ : Region) = _
    rw [rhs]
    rfl
  have sp : Crypto.BlsFp2Add.RISCV64.stack cpu = childFrame c.cpu 112 := by
    change Region.mk (s.reg 2#5 - 112#64) 112 = Region.mk ((layout c.cpu).workBase - 112#64) 112
    rw [entry.pointers.work]
  have pool : Crypto.BlsFp2Add.RISCV64.constants cpu = shortPool c.cpu := pool_eq (s := s) entry
  have pc : cpu.pc = (anchor c.cpu riscvAddDelta).pc := entry.pc
  have img (j : Crypto.BlsFp2Add.RISCV64.Image) : j.addr cpu = (Image.add j).address c.cpu := add_at pc j
  have valid := valid_layout c
  have fitD := result.valid valid
  have fitA := a.valid valid
  have fitB := b.valid valid
  have fitS := child_frame_valid c (n := 112) (by decide)
  have fitP := short_pool_valid c
  have heldS (p : Addr) (hit : (childFrame c.cpu 112).Contains p) :=
    child_frame_inside c (by decide) p hit
  have link : (s.reg 1#5).toNat % 2 = 0 := by
    rw [entry.link, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have evenBase := c.mapped.aligned .wrapper
    change c.cpu.pc.toNat % 2 = 0 at evenBase
    omega
  have bound : Boundary cpu := {
    even := pc.symm ▸ ctx.mapped.aligned (.add .caller)
    linked := link
    dstValid := d ▸ fitD
    leftValid := l ▸ fitA
    rightValid := r ▸ fitB
    tableValid := pool ▸ fitP
    stackValid := sp ▸ fitS
    stackLeft := by rw [sp, l]; exact fun p h => a.outsideChild valid h.2 (heldS p h.1)
    stackRight := by rw [sp, r]; exact fun p h => b.outsideChild valid h.2 (heldS p h.1)
    stackOutput := by rw [sp, d]; exact fun p h => result.outsideChild valid h.2 (heldS p h.1)
    stackPool := by
      rw [sp, pool]
      exact fun p h => c.separated p (.inr (child_inside c p (heldS p h.1)))
        (.inr (.inl (short_pool_held c p h.2)))
    dstPool := by
      rw [d, pool]
      exact fun p h => c.separated p (output_exclusive c i p h.1) (.inr (.inl (short_pool_held c p h.2)))
    aliasLeft := by rw [d, l]; exact operand_alias valid i a
    aliasRight := by rw [d, r]; exact operand_alias valid i b
    canonicalLeft := by
      rw [l]
      change (Crypto.BlsFp6Neg.readFp2 (restrictMem v s.mem) (a.address (layout c.cpu))).canonical
      rw [view_read_coefficients]
      exact ca
    canonicalRight := by
      rw [r]
      change (Crypto.BlsFp6Neg.readFp2 (restrictMem v s.mem) (b.address (layout c.cpu))).canonical
      rw [view_read_coefficients]
      exact cb
    modulus := by
      rw [pool]
      change readLimbs (restrictMem v s.mem) (shortPool c.cpu).base = _
      rw [show readLimbs (restrictMem v s.mem) (shortPool c.cpu).base =
        readLimbs s.mem (shortPool c.cpu).base from default_view_read_words _ _ _]
      exact short_pool_match c ctx
  }
  refine ⟨bound, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j; rw [img]; exact child_code_view c ctx (.add j)
  · intro j; rw [img]; exact child_exec_view c ctx (.add j)
  · intro j; rw [img]; exact ctx.mapped.aligned (.add j)
  · rw [l]; exact restrict_reads fitA (read_operand c ctx a sa) (fun p hit => .inl (.inr ⟨a, by simp, hit⟩))
  · rw [r]; exact restrict_reads fitB (read_operand c ctx b sb) (fun p hit => .inl (.inr ⟨b, by simp, hit⟩))
  · rw [pool]
    exact restrict_reads fitP (short_pool_read c ctx) (fun p hit => .inl (.inl (.inr (.inl (short_pool_held c p hit)))))
  · rw [d]
    exact restrict_writes fitD (write_operand c ctx i) (fun _ h => .inr h)
  · rw [sp]
    exact restrict_reads fitS (child_read c ctx (by decide) (by decide)) (fun _ h => .inr (.inl h))
  · rw [sp]
    exact restrict_writes fitS (child_write c ctx (by decide) (by decide)) (fun _ h => .inl h)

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




private theorem platform (s : CPU) (r : Reg) (held : r = 3#5 ∨ r = 4#5) :
    (BlsFp2Add.RISCV64.execute s).reg r = s.reg r := by
  unfold BlsFp2Add.RISCV64.execute afterLast lastCall afterFirst firstCall lowerSetup upperSetup
  have decoder i : (BlsFp2Add.RISCV64.callInstruction i).registerTarget = some 1#5 := by cases i <;> rfl
  have keep (i : Bool) (s : CPU) : (Crypto.BlsFp2Add.RISCV64.dispatch i s).reg r = s.reg r := by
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



set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem execute {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (i : Fin 8) (a b : Operand) {off : Nat} (entry : Entered c.cpu s ⟨i, .add a b⟩ off)
    (even : off % 2 = 0) (sa : a.group ≠ .result) (sb : b.group ≠ .result)
    (ca : reduced (read (layout c.cpu) s.mem a)) (cb : reduced (read (layout c.cpu) s.mem b)) :
    ∃ out, ChildResult c s out ⟨i, .add a b⟩ (observation (view (childScope c.cpu i 112 [a,b]) s)) := by
  let sc := childScope c.cpu i 112 [a,b]
  let cpu := view sc s
  obtain ⟨bnd, mapping, granted⟩ := inputs c ctx i a b entry even sa sb ca cb
  have nested := BlsFp2Add.RISCV64.run bnd mapping granted
  have located : cpu.pc = (anchor c.cpu riscvAddDelta).pc := entry.pc
  obtain ⟨out, path, same, ctxOut, frame⟩ := restore_add c nested located s rfl ctx
  have serial := BlsFp2Add.RISCV64.serial cpu bnd
  have regs (r : Reg) : (BlsFp2Add.RISCV64.execute cpu).reg r = out.reg r :=
    (congrArg (fun q : CPU => q.reg r) same).trans (view_register _ _ _)
  have pc := (congrArg CPU.pc same).symm.trans serial.pc
  have outside (p : Addr) (childApart : ¬(layout c.cpu).child.Contains p)
      (outApart : ¬((Operand.work i).region (layout c.cpu)).Contains p) :
      out.mem.cells p = s.mem.cells p := kept_child c (by decide) frame p childApart outApart
  refine ⟨out, ⟨path, ctxOut, ⟨?_, ?_⟩, outside, pc, (regs _).symm.trans serial.stack, ?_⟩⟩
  · have words := serial_words cpu
    have dst : cpu.reg 10#5 = ((Operand.work i).address (layout c.cpu)) := entry.argument0 (.work i) rfl
    have lhs : cpu.reg 11#5 = (a.address (layout c.cpu)) := entry.argument1 a rfl
    have rhs : cpu.reg 12#5 = (b.address (layout c.cpu)) := entry.argument2 b rfl
    have memory := serial.memory
    rw [congrArg CPU.mem same, view_mem] at memory
    rw [← memory] at words
    change Crypto.BlsFp6Neg.readFp2 (restrictMem sc out.mem) (cpu.reg 10#5) = carried cpu at words
    rw [view_read_coefficients, dst] at words
    change (Crypto.BlsFp6Neg.readFp2 out.mem (((Operand.work i).address (layout c.cpu)))).values = _
    rw [words]
    have leftWords : readCoefficients cpu.mem (left cpu).base =
        Crypto.BlsFp6Neg.readFp2 s.mem ((a.address (layout c.cpu))) := by
      change Crypto.BlsFp6Neg.readFp2 (restrictMem sc s.mem) (s.reg 11#5) = _
      rw [show s.reg 11#5 = _ from lhs, view_read_coefficients]
    have rightWords : readCoefficients cpu.mem (right cpu).base =
        Crypto.BlsFp6Neg.readFp2 s.mem ((b.address (layout c.cpu))) := by
      change Crypto.BlsFp6Neg.readFp2 (restrictMem sc s.mem) (s.reg 12#5) = _
      rw [show s.reg 12#5 = _ from rhs, view_read_coefficients]
    have numeric : (carried cpu).values = BlsFp2Add.reference
        (readCoefficients cpu.mem (left cpu).base).bytes (readCoefficients cpu.mem (right cpu).base).bytes :=
      BlsFp2Add.coefficients_reference _ _ bnd.canonicalLeft bnd.canonicalRight
    rw [leftWords, rightWords] at numeric
    unfold BlsFp2Add.reference BlsFpAdd.reference at numeric
    simp only [BlsFp2Add.Coefficients.bytes, ofLE_words] at numeric
    exact numeric
  · intro op distinct
    exact preserved_read (valid_layout c) distinct.symm outside
  · exact kept_of_saved
      ⟨(regs _).symm.trans (platform cpu _ (.inl rfl)), (regs _).symm.trans (platform cpu _ (.inr rfl))⟩
      (fun j => (regs _).symm.trans (serial.restored j))

end Crypto.BlsFp6Inverse.RISCV64.Add
