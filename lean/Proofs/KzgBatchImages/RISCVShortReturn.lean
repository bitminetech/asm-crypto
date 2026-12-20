import Proofs.KzgBatchImages.RISCVReturn
import Proofs.KzgBatchImages.RISCVShort

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 550000

namespace Crypto.Kzg.BatchImages.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Poly1305.RISCV64 (execute reservedStack savedOffset frameSlotAddress)
open BatchResult (required)

def scratchArg : Wrapper → Reg
  | .blob => 14
  | .cell => 15
  | .recover => 13

def entryCap (w : Wrapper) (s : CPU) :=
  ((stackMemory s).read64 (s.reg (scratchArg w))).toNat

def leavePC : Wrapper → Addr
  | .blob => 1278
  | .cell => 1336
  | .recover => 1136

def beforeLeave (w : Wrapper) (s : CPU) : CPU :=
  let u := execute (startCode w) s
  match w with
  | .cell => execute [cellJump] (report (execute VerifyCellKzgProofBatch.RISCV64.guardOps u))
  | .blob => report (execute (ops true) u)
  | .recover => report (execute (ops false) u)

def shortRun (w : Wrapper) (s : CPU) := execute (leave w) (beforeLeave w s)

def Returned {α : Type} (w : Wrapper) (s : CPU) (ref : Addr × Option α) : Prop :=
  let out := shortRun w s
  let mem := stackMemory s
  (beforeLeave w s).pc = s.pc + leavePC w ∧ ref = (out.reg 10, none) ∧
  out.reg 2 = s.reg 2 ∧ out.pc = mem.read64 (s.reg 2 - 112#64) &&& ~~~(1#64) ∧
  out.mem = mem ∧ ∀ slot ∈ frameSlots, out.reg slot.register =
    mem.read64 (reservedStack s (locals w) + savedOffset (locals w) slot)

private theorem finish_short {α : Type} (w : Wrapper) (s t : CPU) (ref : Addr × Option α)
    (eq : beforeLeave w s = t) (pc : t.pc = s.pc + leavePC w)
    (result : ref = (t.reg 10, none))
    (sp : t.reg 2 = reservedStack s (locals w)) (mem : t.mem = stackMemory s) :
    Returned w s ref := by
  have fb : t.reg 2 + BitVec.ofNat 64 (locals w) = s.reg 2 - 112#64 := by
    rw [sp, reservedStack]
    cases w <;> simp [locals] <;> bv_omega
  obtain ⟨value,stack,link,memory,regs⟩ := leave_effect w t
  dsimp only [Returned,shortRun]
  rw [eq, value, stack, link, memory, fb, mem, sp, reservedStack, BitVec.sub_add_cancel]
  have sp' : t.reg 2#5 = reservedStack s (locals w) := sp
  simp only [frameSlotAddress, sp', mem] at regs
  exact ⟨pc,result,rfl,rfl,rfl,regs⟩

private theorem report_sp (s : CPU) : (report s).reg 2 = s.reg 2 := by
  simp (config := {decide := true}) [report, reportShort, Crypto.BlsXmd.RISCV64.li,
    Crypto.BlsXmd.RISCV64.ins, Crypto.BlsXmd.RISCV64.lift, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.put, CPU.reg, CPU.advance]

private theorem final_stack (u : CPU) (blob : Bool) :
    (execute ((ops blob).drop 3) u).reg 2 = u.reg 2 := by
  cases blob <;> simp (config := {decide := true}) [execute, ops, guardOps,
    Crypto.BlsXmd.RISCV64.ld, Crypto.BlsXmd.RISCV64.ins, Crypto.BlsXmd.RISCV64.br,
    Crypto.BlsXmd.RISCV64.lift, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.put, CPU.reg, CPU.advance]
  all_goals split <;> simp

private theorem report_stack (s : CPU) (blob : Bool) :
    (report (execute (ops blob) s)).reg 2 = s.reg 2 := by
  have h : execute (ops blob) s = execute ((ops blob).drop 3) (execute ((ops blob).take 3) s) := by
    cases blob <;> rfl
  rw [report_sp, h, prepare, final_stack]
  simp (config := {decide := true}) [prepared, CPU.put, CPU.reg]

private theorem cell_finish {α : Type} (s t : CPU) (ref : Addr × Option α)
    (eq : beforeLeave .cell s = execute [cellJump] t) (pc : t.pc = s.pc + 1368#64)
    (result : ref = (t.reg 10, none)) (sp : t.reg 2 = reservedStack s (locals .cell))
    (mem : t.mem = stackMemory s) : Returned .cell s ref := by
  rw [jump_effect] at eq
  refine finish_short .cell s _ _ eq ?_ result sp mem
  change t.pc - 32#64 = _
  rw [pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem cell_stack (s : CPU) :
    (report (execute VerifyCellKzgProofBatch.RISCV64.guardOps s)).reg 2 = s.reg 2 := by
  simp (config := {decide := true}) [report, reportShort, Crypto.BlsXmd.RISCV64.li,
    execute, VerifyCellKzgProofBatch.RISCV64.guardOps,
    Crypto.BlsXmd.RISCV64.ld, Crypto.BlsXmd.RISCV64.ins, Crypto.BlsXmd.RISCV64.br,
    Crypto.BlsXmd.RISCV64.lift, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.put, CPU.reg, CPU.advance]
  all_goals split <;> simp

theorem blob_short_return (s : CPU) (v : VerifyBlobKzgProofBatch.Input)
    (cap : v.capacity = entryCap .blob s)
    (n : v.blobs.size = (listCount s).toNat) (fits : BlobCount (listCount s))
    (short : v.capacity < required v.blobs.size) :
    Returned .blob s (VerifyBlobKzgProofBatch.reference v) := by
  let u := execute (startCode .blob) s
  obtain ⟨pc,sp,mem,_,args⟩ := start_effect .blob s
  change u.mem = _ at mem
  change arguments s u .blob at args
  simp only [arguments] at args
  have capEq : v.capacity = (capacity u true).toNat := by
    simp only [capacity, if_true, mem, args.1]
    exact cap
  have countEq : count u true = listCount s := args.2.2
  have nEq : v.blobs.size = (count u true).toNat := by rw [countEq, n]
  have fit : BlobCount (count u true) := by rw [countEq]; exact fits
  obtain ⟨_,value,land,memory⟩ := blob_short_path v u s.pc pc capEq nEq fit short
  have stack := report_stack u true
  let t := report (execute (ops true) u)
  exact finish_short .blob s t _ rfl land value (stack.trans sp) (memory.trans mem)

theorem cell_short_return (s : CPU) (v : VerifyCellKzgProofBatch.Input)
    (cap : v.capacity = entryCap .cell s)
    (n : v.commitments.size = (listCount s).toNat) (fits : VerifyCellKzgProofBatch.CountFits (listCount s))
    (short : v.capacity < required v.commitments.size) :
    Returned .cell s (VerifyCellKzgProofBatch.reference v) := by
  let u := execute (startCode .cell) s
  obtain ⟨pc,sp,mem,_,args⟩ := start_effect .cell s
  change u.mem = _ at mem
  change arguments s u .cell at args
  simp only [arguments] at args
  have capEq : v.capacity = (VerifyCellKzgProofBatch.RISCV64.capacity u).toNat := by
    simp only [VerifyCellKzgProofBatch.RISCV64.capacity, mem, args.2.2.2.2.1]
    exact cap
  have countEq : u.reg 24 = listCount s := args.2.2.2.2.2.2
  have nEq : v.commitments.size = (u.reg 24).toNat := by rw [countEq, n]
  have fit : VerifyCellKzgProofBatch.CountFits (u.reg 24) := by rw [countEq]; exact fits
  obtain ⟨_,value,land,memory⟩ := cell_short_path v u s.pc pc capEq nEq fit short
  have stack := cell_stack u
  let t := report (execute VerifyCellKzgProofBatch.RISCV64.guardOps u)
  exact cell_finish s t _ rfl land value (stack.trans sp) (memory.trans mem)

theorem recovery_short_return (s : CPU) (v : RecoverCellsAndKzgProofs.Input)
    (cap : v.capacity = entryCap .recover s)
    (short : v.capacity < required 0) :
    Returned .recover s (RecoverCellsAndKzgProofs.reference v) := by
  let u := execute (startCode .recover) s
  obtain ⟨pc,sp,mem,_,args⟩ := start_effect .recover s
  change u.mem = _ at mem
  change arguments s u .recover at args
  simp only [arguments] at args
  have capEq : v.capacity = (capacity u false).toNat := by
    simp only [capacity, if_false, Bool.false_eq_true, mem, args.2.2.1]
    exact cap
  obtain ⟨_,value,land,memory⟩ := recovery_short_path v u s.pc pc capEq short
  have stack := report_stack u false
  let t := report (execute (ops false) u)
  exact finish_short .recover s t _ rfl land value (stack.trans sp) (memory.trans mem)

#print axioms blob_short_return
#print axioms cell_short_return
#print axioms recovery_short_return

end Crypto.Kzg.BatchImages.RISCV64
