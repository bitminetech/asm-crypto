import Proofs.BlsFp6Inverse.RISCVShortBounds
import Proofs.BlsFp2MulNr.RISCVEqual

namespace Crypto.BlsFp6Inverse.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrict_reads restrict_writes
  view_read_coefficients view_register view_mem default_view_read_words)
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
theorem inputs {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (i : Fin 8) (a : Operand) {off : Nat} (go : Entered c.cpu s ⟨i, .nonresidue a⟩ off)
    (even : off % 2 = 0) (source : a.group ≠ .result) (aCan : reduced (read (layout c.cpu) s.mem a)) :
    let cpu := view (childScope c.cpu i 160 [a]) s
    Boundary cpu ∧ BlsFp2MulNr.RISCV64.Placed cpu cpu ∧ Permissions cpu cpu := by
  let v := childScope c.cpu i 160 [a]
  let cpu := view v s
  have dst : s.reg 10#5 = ((Operand.work i).address (layout c.cpu)) := go.argument0 (.work i) rfl
  have src : s.reg 11#5 = (a.address (layout c.cpu)) := go.argument1 a rfl
  have d : destination cpu = fp2Region (((Operand.work i).address (layout c.cpu))) := by
    change fp2Region (s.reg 10#5) = _
    rw [dst]
  have l : left cpu = fp2Region ((a.address (layout c.cpu))) := by
    change fp2Region (s.reg 11#5) = _
    rw [src]
  have sp : BlsFp2MulNr.RISCV64.stack cpu = childFrame c.cpu 160 := by
    change (⟨s.reg 2#5 - 160#64, 160⟩ : Region) = _
    change Region.mk (s.reg 2#5 - 160#64) 160 = Region.mk ((layout c.cpu).workBase - 160#64) 160
    rw [go.pointers.work]
  have pc : cpu.pc = (anchor c.cpu riscvNonresidueDelta).pc := go.pc
  have poolAddr : BlsFp2MulNr.RISCV64.constants cpu = shortPool c.cpu := by
    unfold BlsFp2MulNr.RISCV64.constants
    rw [pc]
    simp only [BlsFp2MulNr.RISCV64.CallSite.callee, BlsFp2MulNr.RISCV64.CallSite.delta, BlsFp2MulNr.riscvSubDelta,
      BlsFpSub.riscvModulusOffset, anchor, shortPool, Crypto.HMACSHA256.regionSlice,
      Crypto.BlsFp2Inverse.RISCV64.poolArea, Crypto.BlsFp2Inverse.RISCV64.inverseAt, inverseBase,
      Crypto.BlsFpInverse.RISCV64.poolArea, Crypto.BlsFpInverse.RISCV64.powAt,
      Crypto.BlsFpPow.RISCV64.poolArea, Crypto.BlsFpPow.RISCV64.calleeBase, BitVec.add_zero, BitVec.add_assoc]
    rfl
  have img (j : BlsFp2MulNr.RISCV64.Image) : j.addr cpu = (Image.nonresidue j).address c.cpu :=
    nonresidue_at pc j
  have fitD := (Operand.work i).valid (valid_layout c)
  have fitL := a.valid (valid_layout c)
  have fitS := child_frame_valid c (n := 160) (by decide)
  have fitP := short_pool_valid c
  have heldS (p : Addr) (h : (childFrame c.cpu 160).Contains p) :=
    child_frame_inside c (by decide) p h
  have link : (s.reg 1#5).toNat % 2 = 0 := by
    rw [go.link, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have evenBase := c.mapped.aligned .wrapper
    change c.cpu.pc.toNat % 2 = 0 at evenBase
    omega
  have bound : Boundary cpu := {
    evenPC := by rw [pc]; exact ctx.mapped.aligned (.nonresidue .wrapper)
    evenReturn := link
    stackValid := by rw [sp]; exact fitS
    sourceValid := by rw [l]; exact fitL
    resultValid := by rw [d]; exact fitD
    tableValid := by rw [poolAddr]; exact fitP
    stackSource := by rw [sp, l]; exact fun p h => a.outsideChild (valid_layout c) h.2 (heldS p h.1)
    stackResult := by rw [sp, d]; exact fun p h => (Operand.work i).outsideChild (valid_layout c) h.2 (heldS p h.1)
    stackTable := by
      rw [sp, poolAddr]
      exact fun p h => c.separated p (.inr (child_inside c p (heldS p h.1))) (.inr (.inl (short_pool_held c p h.2)))
    resultTable := by
      rw [d, poolAddr]
      exact fun p h => c.separated p (output_exclusive c i p h.1) (.inr (.inl (short_pool_held c p h.2)))
    canonical := by
      change (readFp2 (restrictMem v s.mem) (s.reg 11#5)).canonical
      rw [src, view_read_coefficients]
      exact aCan
    modulus := by
      rw [poolAddr]
      change readWords (restrictMem v s.mem) (shortPool c.cpu).base = _
      rw [default_view_read_words]
      exact short_pool_match c ctx
  }
  refine ⟨bound, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j; rw [img]; exact child_code_view c ctx (.nonresidue j)
  · intro j; rw [img]; exact child_exec_view c ctx (.nonresidue j)
  · intro j; rw [img]; exact ctx.mapped.aligned (.nonresidue j)
  · rw [l]
    exact restrict_reads fitL (read_operand c ctx a source) (fun p hit => .inl (.inr ⟨a, by simp, hit⟩))
  · rw [poolAddr]
    exact restrict_reads fitP (short_pool_read c ctx) (fun p hit => .inl (.inl (.inr (.inl (short_pool_held c p hit)))))
  · rw [d]
    exact restrict_writes fitD (write_operand c ctx i) (fun _ h => .inr h)
  · rw [sp]
    exact restrict_reads fitS (child_read c ctx (by decide) (by decide)) (fun _ h => .inr (.inl h))
  · rw [sp]
    exact restrict_writes fitS (child_write c ctx (by decide) (by decide)) (fun _ h => .inl h)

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
theorem execute {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (i : Fin 8) (a : Operand) {off : Nat} (go : Entered c.cpu s ⟨i, .nonresidue a⟩ off)
    (even : off % 2 = 0) (source : a.group ≠ .result)
    (aCan : reduced (read (layout c.cpu) s.mem a)) :
    ∃ out, ChildResult c s out ⟨i, .nonresidue a⟩
      (observation (view (childScope c.cpu i 160 [a]) s)) := by
  let scope := childScope c.cpu i 160 [a]
  let cpu := view scope s
  obtain ⟨bnd, mapping, granted⟩ := inputs c ctx i a go even source aCan
  have nested := BlsFp2MulNr.RISCV64.run cpu bnd mapping granted
  obtain ⟨out, path, same, ctxOut, frame⟩ := restore_nonresidue c nested go.pc s rfl ctx
  have add := BlsFp2MulNr.RISCV64.add_effect cpu bnd (BlsFp2MulNr.RISCV64.subtract_effect cpu bnd)
  have copied := BlsFp2MulNr.RISCV64.copy_effect cpu bnd (BlsFp2MulNr.RISCV64.ready_copy cpu add)
  have serial := BlsFp2MulNr.RISCV64.serial_abi cpu bnd add copied
  have regs (r : Reg) : (BlsFp2MulNr.RISCV64.complete cpu).reg r = out.reg r :=
    (congrArg (fun q : CPU => q.reg r) same).trans (view_register _ _ _)
  have pc := (congrArg CPU.pc same).symm.trans serial.returns
  have outside (p : Addr) (stack : ¬(layout c.cpu).child.Contains p)
      (target : ¬((Operand.work i).region (layout c.cpu)).Contains p) :
      out.mem.cells p = s.mem.cells p := kept_child c (by decide) frame p stack target
  refine ⟨out, ⟨path, ctxOut, ⟨?_, ?_⟩, outside, pc, (regs _).symm.trans serial.stack, ?_⟩⟩
  · have words := BlsFp2MulNr.RISCV64.result_words cpu bnd add copied
    have memory := serial.memory
    rw [congrArg CPU.mem same, view_mem] at memory
    rw [← memory] at words
    change readFp2 (restrictMem scope out.mem) (cpu.reg 10#5) = _ at words
    rw [view_read_coefficients, show cpu.reg 10#5 = ((Operand.work i).address (layout c.cpu)) from go.argument0 (.work i) rfl] at words
    change (readFp2 out.mem (((Operand.work i).address (layout c.cpu)))).values = _
    rw [words]
    have numeric := BlsFp2MulNr.coefficients_reference _ bnd.canonical
    have source : input cpu = (a.address (layout c.cpu)) := go.argument1 a rfl
    have wordsIn : readCoefficients cpu.mem (input cpu) = readFp2 s.mem ((a.address (layout c.cpu))) := by
      change readFp2 (restrictMem scope s.mem) (s.reg 11#5) = _
      rw [show s.reg 11#5 = _ from source, view_read_coefficients]
    change (BlsFp2MulNr.multiplyNonresidue (readCoefficients cpu.mem (input cpu))).values =
      BlsFp2MulNr.reference (readCoefficients cpu.mem (input cpu)).bytes at numeric
    rw [wordsIn] at numeric ⊢
    unfold BlsFp2MulNr.reference at numeric
    simp only [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words] at numeric
    exact numeric
  · intro op distinct
    exact preserved_read (valid_layout c) distinct.symm outside
  · exact kept_of_saved
      ⟨(regs _).symm.trans (platform cpu _ (.inl rfl)), (regs _).symm.trans (platform cpu _ (.inr rfl))⟩
      (fun j => (regs _).symm.trans (serial.saved j))

end Nonresidue
end Crypto.BlsFp6Inverse.RISCV64
