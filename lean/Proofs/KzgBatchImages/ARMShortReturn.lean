import Proofs.KzgBatchImages.ARMReturn
import Proofs.KzgBatchImages.ARMShort

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 550000

namespace Crypto.Kzg.BatchImages.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister)
open Crypto.ChaCha20.ARM64 (execute)
open BatchResult (required)

def scratchArg : Wrapper → Reg
  | .blob => .x4
  | .cell => .x5
  | .recover => .x3

structure ShortFrame (w : Wrapper) (s : State) : Prop where
  align : s.spAligned = true
  aligned : (s.sp - 96#64) &&& 15#64 = 0#64
  write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  read : ∀ i : Fin 12, (frameMem s 96).canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  list : w ≠ .recover → (frameMem s 96).canRead (s.readReg64 .x1 + 16) 8 = true
  scratch : (frameMem s 96).canRead (s.readReg64 (scratchArg w)) 8 = true

def entryCap (w : Wrapper) (s : State) :=
  ((frameMem s 96).read64 (s.readReg64 (scratchArg w))).toNat

def leavePC : Wrapper → BitVec 64
  | .blob => 1468
  | .cell => 1840
  | .recover => 1108

def beforeLeave (w : Wrapper) (s : State) : State :=
  let u := runDecoded (startCode w) s
  match w with
  | .cell => runDecoded [cellJump] (report (runDecoded VerifyCellKzgProofBatch.ARM64.guardOps u))
  | .blob => report (runDecoded (guardOps true) u)
  | .recover => report (runDecoded (guardOps false) u)

def shortRun (w : Wrapper) (s : State) := runDecoded (leave w) (beforeLeave w s)

def Returned {α : Type} (w : Wrapper) (s : State) (ref : BitVec 64 × Option α) : Prop :=
  let out := shortRun w s
  let mem := frameMem s 96
  (beforeLeave w s).pc = s.pc + leavePC w ∧ ref = (out.readReg64 .x0, none) ∧
  out.status = s.status ∧ out.sp = s.sp ∧ out.pc = mem.read64 (s.sp - 96#64 + 8) ∧
  out.mem = mem ∧ ∀ i : Fin 12, out.readReg64 (savedRegister i.val) =
    mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val))

private theorem finish_short {α : Type} (w : Wrapper) (s t : State) (ref : BitVec 64 × Option α)
    (frame : ShortFrame w s) (eq : beforeLeave w s = t) (pc : t.pc = s.pc + leavePC w)
    (result : ref = (t.readReg64 .x0, none)) (status : t.status = s.status)
    (sp : t.sp = s.sp - stackBytes w) (mem : t.mem = frameMem s 96) : Returned w s ref := by
  have fb : frameBase w t = s.sp - 96#64 := by
    cases w <;> simp [frameBase, sp, stackBytes] <;> bv_omega
  obtain ⟨value,health,stack,link,memory,regs⟩ := leave_effect w t
    (by rw [fb, frame.aligned]; rfl) (by rw [fb,mem]; exact frame.read)
  dsimp only [Returned,shortRun]
  rw [eq, value, health, stack, link, memory, fb, mem, BitVec.sub_add_cancel]
  rw [fb, mem] at regs
  exact ⟨pc,result,status,rfl,rfl,rfl,regs⟩

private theorem report_stack (s : State) (blob : Bool)
    (read : s.mem.canRead (s.readReg64 (if blob then .x23 else .x22)) 8 = true) :
    (report (runDecoded (guardOps blob) s)).sp = s.sp := by
  let u := execute amount (execute (scale blob) s)
  have grant : u.mem.canRead (u.readReg64 (if blob then .x23 else .x22)) 8 = true := by
    unfold u
    rw [amount_effect, scaled]
    cases blob <;> exact read
  change (execute reportShort (execute (capacityBranch (if blob then 1400 else 1036))
    (execute compareSize (execute (loadSize blob) u)))).sp = _
  rw [capacity_effect, load_size _ _ grant]
  unfold u
  rw [amount_effect, scaled]
  rfl

open VerifyCellKzgProofBatch.ARM64 in
private theorem cell_stack (s : State) (read : s.mem.canRead (s.readReg64 .x24) 8 = true) :
    (report (runDecoded VerifyCellKzgProofBatch.ARM64.guardOps s)).sp = s.sp := by
  let t := execute VerifyCellKzgProofBatch.ARM64.loadSize s
  change (execute reportShort (execute VerifyCellKzgProofBatch.ARM64.capacityBranch
    (execute VerifyCellKzgProofBatch.ARM64.compareSize (execute VerifyCellKzgProofBatch.ARM64.amount
    (execute VerifyCellKzgProofBatch.ARM64.scale t))))).sp = _
  unfold t
  rw [VerifyCellKzgProofBatch.ARM64.capacity_effect, VerifyCellKzgProofBatch.ARM64.amount_effect,
    VerifyCellKzgProofBatch.ARM64.scaled, VerifyCellKzgProofBatch.ARM64.load_size _ read]
  rfl

theorem blob_short_return (s : State) (v : VerifyBlobKzgProofBatch.Input)
    (frame : ShortFrame .blob s)
    (cap : v.capacity = entryCap .blob s)
    (n : v.blobs.size = (listCount s).toNat) (fits : BlobCount (listCount s))
    (short : v.capacity < required v.blobs.size) :
    Returned .blob s (VerifyBlobKzgProofBatch.reference v) := by
  let u := runDecoded (startCode .blob) s
  obtain ⟨ok,pc,sp,mem,_,a23,a24,args⟩ := start_effect .blob s frame.align frame.aligned frame.write frame.list
  change u.mem = _ at mem
  change arguments s u .blob at args
  change u.readReg64 .x23 = _ at a23
  change u.readReg64 .x24 = _ at a24
  simp only [arguments] at args
  have capEq : v.capacity = (capacity u true).toNat := by
    simp only [capacity, if_true, mem, a23]
    exact cap
  have grant : u.mem.canRead (u.readReg64 .x23) 8 = true := by
    rw [mem, a23]
    exact frame.scratch
  have countEq : count u true = listCount s := args
  have nEq : v.blobs.size = (count u true).toNat := by rw [countEq, n]
  have fit : BlobCount (count u true) := by rw [countEq]; exact fits
  obtain ⟨_,value,land,memory,health⟩ := blob_short_path v u s.pc pc capEq nEq grant fit short
  have stack := report_stack u true grant
  let t := report (runDecoded (guardOps true) u)
  exact finish_short .blob s t _ frame rfl land value (health.trans ok) (stack.trans sp) (memory.trans mem)

theorem cell_short_return (s : State) (v : VerifyCellKzgProofBatch.Input)
    (frame : ShortFrame .cell s)
    (cap : v.capacity = entryCap .cell s)
    (n : v.commitments.size = (listCount s).toNat) (fits : VerifyCellKzgProofBatch.CountFits (listCount s))
    (short : v.capacity < required v.commitments.size) :
    Returned .cell s (VerifyCellKzgProofBatch.reference v) := by
  let u := runDecoded (startCode .cell) s
  obtain ⟨ok,pc,sp,mem,_,a23,a24,args⟩ := start_effect .cell s frame.align frame.aligned frame.write frame.list
  change u.mem = _ at mem
  change arguments s u .cell at args
  change u.readReg64 .x23 = _ at a23
  change u.readReg64 .x24 = _ at a24
  simp only [arguments] at args
  have capEq : v.capacity = (VerifyCellKzgProofBatch.ARM64.capacity u).toNat := by
    simp only [VerifyCellKzgProofBatch.ARM64.capacity, mem, a24]
    exact cap
  have grant : u.mem.canRead (u.readReg64 .x24) 8 = true := by
    rw [mem, a24]
    exact frame.scratch
  have countEq : u.readReg64 .x26 = listCount s := args.2.2.2.2
  have nEq : v.commitments.size = (u.readReg64 .x26).toNat := by rw [countEq, n]
  have fit : VerifyCellKzgProofBatch.CountFits (u.readReg64 .x26) := by rw [countEq]; exact fits
  obtain ⟨_,value,land,memory,health⟩ := cell_short_path v u s.pc pc capEq nEq grant fit short
  have stack := cell_stack u grant
  let t := report (runDecoded VerifyCellKzgProofBatch.ARM64.guardOps u)
  have j := jump_effect t
  refine finish_short .cell s _ _ frame j ?_ value (health.trans ok) (stack.trans sp) (memory.trans mem)
  change t.pc = _ at land
  change t.pc - 36#64 = _
  rw [land, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem recovery_short_return (s : State) (v : RecoverCellsAndKzgProofs.Input)
    (frame : ShortFrame .recover s)
    (cap : v.capacity = entryCap .recover s)
    (short : v.capacity < required 0) :
    Returned .recover s (RecoverCellsAndKzgProofs.reference v) := by
  let u := runDecoded (startCode .recover) s
  obtain ⟨ok,pc,sp,mem,_,a23,a24,args⟩ := start_effect .recover s frame.align frame.aligned frame.write frame.list
  change u.mem = _ at mem
  change arguments s u .recover at args
  change u.readReg64 .x23 = _ at a23
  change u.readReg64 .x24 = _ at a24
  simp only [arguments] at args
  have capEq : v.capacity = (capacity u false).toNat := by
    simp only [capacity, if_false, Bool.false_eq_true, mem, args.2.2]
    exact cap
  have grant : u.mem.canRead (u.readReg64 .x22) 8 = true := by
    rw [mem, args.2.2]
    exact frame.scratch
  obtain ⟨_,value,land,memory,health⟩ := recovery_short_path v u s.pc pc capEq grant short
  have stack := report_stack u false grant
  let t := report (runDecoded (guardOps false) u)
  exact finish_short .recover s t _ frame rfl land value (health.trans ok) (stack.trans sp) (memory.trans mem)

#print axioms blob_short_return
#print axioms cell_short_return
#print axioms recovery_short_return

end Crypto.Kzg.BatchImages.ARM64
