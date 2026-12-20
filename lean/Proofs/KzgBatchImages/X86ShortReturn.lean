import Proofs.KzgBatchImages.X86Return
import Proofs.KzgBatchImages.X86Short

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 550000

namespace Crypto.Kzg.BatchImages.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerStack)
open BatchResult (required)

def scratchArg : Wrapper → GPR
  | .blob => .r8
  | .cell => .r9
  | .recover => .rcx

def entryCap (w : Wrapper) (s : Cpu) :=
  ((stackMemory w s).readSize .q (s.regs.get (scratchArg w))).toNat

def leavePC : Wrapper → BitVec 64
  | .blob => 2293
  | .cell => 2327
  | .recover => 1359

def beforeLeave (w : Wrapper) (s : Cpu) : Cpu :=
  let u := execute (startCode w) s
  match w with
  | .cell => step cellJump (report (execute VerifyCellKzgProofBatch.X86_64.guardOps u))
  | .blob => report (execute (guardOps true) u)
  | .recover => report (execute (guardOps false) u)

def shortRun (w : Wrapper) (s : Cpu) := execute (leave w) (beforeLeave w s)

def Returned {α : Type} (w : Wrapper) (s : Cpu) (ref : BitVec 64 × Option α) : Prop :=
  let out := shortRun w s
  let mem := stackMemory w s
  (beforeLeave w s).rip = s.rip + leavePC w ∧ ref = (out.regs.get .rax, none) ∧
  out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp + 8 ∧
  out.rip = mem.readSize .q (s.regs.get .rsp) ∧ out.mem = mem ∧
  ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) =
    mem.readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val)))

private theorem finish_short {α : Type} (w : Wrapper) (s t : Cpu) (ref : BitVec 64 × Option α)
    (link_ok : canonical ((stackMemory w s).readSize .q (s.regs.get .rsp)) = true)
    (eq : beforeLeave w s = t) (pc : t.rip = s.rip + leavePC w)
    (result : ref = (t.regs.get .rax, none)) (live : t.ms = none)
    (sp : t.regs.get .rsp = callerStack s (locals w)) (mem : t.mem = stackMemory w s) :
    Returned w s ref := by
  have fb : t.regs.get .rsp + locals w = s.regs.get .rsp - 48#64 := by
    rw [sp, callerStack, BitVec.sub_add_cancel]
  obtain ⟨value,health,_,stack,link,memory,regs⟩ := leave_effect w t live
    (by rw [mem, fb, BitVec.sub_add_cancel]; exact link_ok)
  dsimp only [Returned,shortRun]
  rw [eq, value, health, stack, link, memory, fb, mem, BitVec.sub_add_cancel]
  simp only [fb, mem] at regs
  exact ⟨pc,result,rfl,by bv_omega,rfl,rfl,regs⟩

private theorem report_sp (s : Cpu) : (report s).regs.get .rsp = s.regs.get .rsp := by
  by_cases live : s.ms = none
  · rw [report, reportShort, step_mov_reg_imm .d .rax _ (show Live s from live)]
    rfl
  · have stopped : s.ms.isSome = true := by cases h : s.ms <;> simp_all
    simp [report,step,Cpu.stopped,stopped]

private theorem report_stack (s : Cpu) (blob : Bool) (live : s.ms = none)
    (target : canonical (s.rip + (if blob then 2261#64 else 1322#64)) = true) :
    (report (execute (guardOps blob) s)).regs.get .rsp = s.regs.get .rsp := by
  rw [report_sp]
  obtain ⟨regs, pc, _, ok⟩ := sized_effect s blob live
  change (step (branch blob) (step (compareSize blob) (sized s blob))).regs.get .rsp = _
  have cmp : (step (compareSize blob) (sized s blob)).regs = (sized s blob).regs ∧
      (step (compareSize blob) (sized s blob)).ms = none ∧
      (step (compareSize blob) (sized s blob)).rip =
        (sized s blob).rip + (if blob then 3#64 else 4#64) := by
    cases blob <;> simp [fromReg,compareSize,step,Cpu.stopped,ok,Op.lockIllegal,wellFormed2,
      Operand.isMem,Cpu.setFlags,Cpu.setRip]
  rw [branch, step_jcc _ _ cmp.2.1 (fun _ => by
    rw [cmp.2.2,pc]; cases blob <;> simp [BitVec.add_assoc] at target ⊢ <;> exact target)]
  simp (config := {decide := true}) [cmp.1,regs,Regs.get_set_ne]

open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open VerifyCellKzgProofBatch.X86_64 in
private theorem cell_stack (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 2301#64) = true) :
    (report (execute VerifyCellKzgProofBatch.X86_64.guardOps s)).regs.get .rsp = s.regs.get .rsp := by
  rw [report_sp]
  simp only [VerifyCellKzgProofBatch.X86_64.guardOps, execute, List.foldl_cons, List.foldl_nil]
  rw [loadSize, step_mov_reg_mem _ _ _ live rfl, VerifyCellKzgProofBatch.X86_64.scale, step_shift_reg_nonzero .shr .q _ _
    (by exact live) (by decide), amount, lea_reg _ _ _ _ _ (by exact live), compare_size _ (by exact live),
    capacityBranch, step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc]; exact target)]
  simp (config := {decide := true}) [Regs.get_set_ne]

theorem blob_short_return (s : Cpu) (v : VerifyBlobKzgProofBatch.Input)
    (live : s.ms = none) (target : canonical (s.rip + 2288#64) = true)
    (link : canonical ((stackMemory .blob s).readSize .q (s.regs.get .rsp)) = true)
    (cap : v.capacity = entryCap .blob s)
    (n : v.blobs.size = (listCount s).toNat) (fits : BlobCount (listCount s))
    (short : v.capacity < required v.blobs.size) :
    Returned .blob s (VerifyBlobKzgProofBatch.reference v) := by
  let u := execute (startCode .blob) s
  obtain ⟨ok,pc,sp,mem,_,args⟩ := start_effect .blob s live
  change u.mem = _ at mem
  change arguments s u .blob at args
  simp only [arguments] at args
  have capEq : v.capacity = (capacity u true).toNat := by
    simp only [capacity, if_true, mem, args.1]
    exact cap
  have countEq : count u true = listCount s := args.2.2
  have nEq : v.blobs.size = (count u true).toNat := by rw [countEq, n]
  have fit : BlobCount (count u true) := by rw [countEq]; exact fits
  obtain ⟨_,value,land,memory,health⟩ := blob_short_path v u s.rip pc capEq nEq ok target fit short
  have stack := report_stack u true ok (by
    change u.rip = _ at pc
    rw [pc, BitVec.add_assoc]
    exact target)
  let t := report (execute (guardOps true) u)
  exact finish_short .blob s t _ link rfl land value health (stack.trans sp) (memory.trans mem)

theorem cell_short_return (s : Cpu) (v : VerifyCellKzgProofBatch.Input)
    (live : s.ms = none) (target : canonical (s.rip + 2345#64) = true)
    (jump : canonical (s.rip + 2327#64) = true)
    (link : canonical ((stackMemory .cell s).readSize .q (s.regs.get .rsp)) = true)
    (cap : v.capacity = entryCap .cell s)
    (n : v.commitments.size = (listCount s).toNat) (fits : VerifyCellKzgProofBatch.CountFits (listCount s))
    (short : v.capacity < required v.commitments.size) :
    Returned .cell s (VerifyCellKzgProofBatch.reference v) := by
  let u := execute (startCode .cell) s
  obtain ⟨ok,pc,sp,mem,_,args⟩ := start_effect .cell s live
  change u.mem = _ at mem
  change arguments s u .cell at args
  simp only [arguments] at args
  have capEq : v.capacity = (VerifyCellKzgProofBatch.X86_64.capacity u).toNat := by
    simp only [VerifyCellKzgProofBatch.X86_64.capacity, mem, args.1]
    exact cap
  have countEq : u.regs.get .rax = listCount s := args.2.1
  have nEq : v.commitments.size = (u.regs.get .rax).toNat := by rw [countEq, n]
  have fit : VerifyCellKzgProofBatch.CountFits (u.regs.get .rax) := by rw [countEq]; exact fits
  obtain ⟨_,value,land,memory,health⟩ := cell_short_path v u s.rip pc capEq nEq ok target fit short
  have stack := cell_stack u ok (by
    change u.rip = _ at pc
    rw [pc, BitVec.add_assoc]
    exact target)
  let t := report (execute VerifyCellKzgProofBatch.X86_64.guardOps u)
  have j := jump_effect t health (by
    change t.rip = _ at land
    rw [land, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact jump)
  refine finish_short .cell s _ _ link j ?_ value health (stack.trans sp) (memory.trans mem)
  change t.rip = _ at land
  change t.rip - 23#64 = _
  rw [land, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem recovery_short_return (s : Cpu) (v : RecoverCellsAndKzgProofs.Input)
    (live : s.ms = none) (target : canonical (s.rip + 1354#64) = true)
    (link : canonical ((stackMemory .recover s).readSize .q (s.regs.get .rsp)) = true)
    (cap : v.capacity = entryCap .recover s)
    (short : v.capacity < required 0) :
    Returned .recover s (RecoverCellsAndKzgProofs.reference v) := by
  let u := execute (startCode .recover) s
  obtain ⟨ok,pc,sp,mem,_,args⟩ := start_effect .recover s live
  change u.mem = _ at mem
  change arguments s u .recover at args
  simp only [arguments] at args
  have capEq : v.capacity = (capacity u false).toNat := by
    simp only [capacity, if_false, Bool.false_eq_true, mem, args.1]
    exact cap
  obtain ⟨_,value,land,memory,health⟩ := recovery_short_path v u s.rip pc capEq ok target short
  have stack := report_stack u false ok (by
    change u.rip = _ at pc
    rw [pc, BitVec.add_assoc]
    exact target)
  let t := report (execute (guardOps false) u)
  exact finish_short .recover s t _ link rfl land value health (stack.trans sp) (memory.trans mem)

#print axioms blob_short_return
#print axioms cell_short_return
#print axioms recovery_short_return

end Crypto.Kzg.BatchImages.X86_64
