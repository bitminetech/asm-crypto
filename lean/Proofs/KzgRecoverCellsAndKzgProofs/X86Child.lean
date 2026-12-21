import Proofs.KzgRecoverCellsAndKzgProofs.X86Prepare

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks

open Crypto.Baseline (Region Authority)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64.Calls
open Crypto.Kzg.BatchImages.IndexCheck.X86_64 (site dispatch target resume)
open Crypto.Kzg.BatchImages
open Crypto.KzgCellIndices.X86_64
open X86
open Crypto.Poly1305.X86_64 (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchImages.X86_64 (stackMemory)
open Crypto.Kzg.BatchImages.IndexCheck.X86_64 (stackReads displacement)
open Crypto.Kzg.VerifyBlobKzgProofBatch

attribute [local irreducible] guarded

def child (v : Input) (s t : Cpu) :=
  entered (site (.recover v)) s.rip t

variable {v : Input} {l : Layout} {s t : Cpu}

theorem Prepared.instruction (p : Prepared l v s t)
    (can : canonical (target (.recover v) s.rip) = true) :
    X86.step (call (site (.recover v))) t = child v s t :=
  call_effect (site (.recover v)) t (base := s.rip) p.pc p.live (by rw [(dispatch false (.recover v) s.rip).2.1]; exact can)

theorem Prepared.memory (p : Prepared l v s t) :
    byteView (child v s t).mem =
    (byteView (spilled s)).write64 (stack s).child (resume (.recover v) s.rip) := by
  simp only [child,entered,p.mem,p.sp,byteView_write64,(dispatch false (.recover v) s.rip).2.2]
  rfl

theorem Prepared.preserved (p : Prepared l v s t) (h : Entry l v s) :
    Layout.StackOnly (stack s) (byteView s.mem) (byteView (child v s t).mem) := by
  rw [p.memory]
  apply (savedCount h.space.room).trans
  have valid : (stack s).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid h.space.room)
      (by change 2352 + 8 ≤ 2448; decide)
  exact Layout.StackOnly.of_region valid (Stack.link_in h.space.room)
    (fun q away => Crypto.ARM64.Imported.write64_cells_outside
      (byteView (spilled s)) (stack s).child q (resume (.recover v) s.rip) away)

theorem Prepared.lengthWord (p : Prepared l v s t) (h : Entry l v s) :
    ((child v s t).mem.readSize .q ((stack s).child + displacement (.recover v))).toNat =
      v.indices.length := by
  have loc : (stack s).child + displacement (.recover v) = (stack s).body + 0#64 := by
    change (stack s).body - 8#64 + 8#64 = _
    bv_omega
  have idx : (guarded s).regs.get .rbp = l.indices.area.base :=
    congrArg Registers.indices h.guardedArgs
  rw [byteView_read64,p.memory,loc]
  change ((byteView (spilled s)).write64 ((stack s).body - 8#64) _
    |>.read64 ((stack s).body + 0#64)).toNat = _
  rw [BitVec.sub_eq_add_neg,StackSlots.other _ _ (-8#64) 0#64 _ (by decide +kernel),
    BitVec.add_zero,spilled,byteView_write64,StackSlots.same,loadCount,idx,h.branch.2,byteView_read64]
  exact h.contents.counts.1

def Prepared.checker (p : Prepared l v s t) (h : Entry l v s)
    (valid : (⟨target (.recover v) s.rip,39⟩ : Region).Valid)
    (align : (stack s).child.toNat % 16 = 8)
    (auth : Authority)
    (code : loaded instructions (target (.recover v) s.rip) (child v s t))
    (fetch : ∀ j < Crypto.Keccak256.byteLength instructions,
      canonical (target (.recover v) s.rip + BitVec.ofNat 64 j) = true ∧
      auth.executable (target (.recover v) s.rip + BitVec.ofNat 64 j))
    (link : canonical (resume (.recover v) s.rip) = true)
    (range : (stackReads (.recover v) (stack s).child).Valid)
    (stackRead : ∀ a, (stackReads (.recover v) (stack s).child).Contains a →
      canonical a = true ∧ auth.readable a)
    (read : ∀ a, l.indices.area.Contains a → canonical a = true ∧ auth.readable a) :
    IndexCheck.X86_64.Entry l.indices (.recover v) s.rip (stack s).child (child v s t) := by
  have dest := (dispatch false (.recover v) s.rip).2.1
  have raw := h.space.transport h.data (p.preserved h)
  have sp : (child v s t).regs.get .rsp = (stack s).child := by
    simp only [child,entered,Regs.get_set_same,p.sp]
    rfl
  refine ⟨p.accepted,raw.data.indicesStored,dest,valid,?_,sp,align,?_,auth,p.live,code,fetch,
    link,?_,p.lengthWord h,range,stackRead,read⟩
  · simpa (config := {decide := true}) [child,entered,Regs.get_set_ne] using p.arg
  · rw [sp,byteView_read64,p.memory,StackSlots.same]
  · simp (config := {decide := true}) only [child,entered,Regs.get_set_ne]
    change t.regs.get .rsi = (stack s).body - 8#64 + 8#64
    rw [p.length]
    bv_omega

#print axioms Prepared.instruction
#print axioms Prepared.checker
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
