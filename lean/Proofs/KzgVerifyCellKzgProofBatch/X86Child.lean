import Proofs.KzgVerifyCellKzgProofBatch.X86Prepare

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance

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

def child (v : Input) (s t : Cpu) :=
  entered (site (.cell v)) s.rip t

variable {v : Input} {l : Layout} {s t : Cpu}

theorem Prepared.instruction (p : Prepared l v s t)
    (can : canonical (target (.cell v) s.rip) = true) :
    X86.step (call (site (.cell v))) t = child v s t :=
  call_effect (site (.cell v)) t (base := s.rip) p.pc p.live (by rw [(dispatch false (.cell v) s.rip).2.1]; exact can)

theorem Prepared.memory (p : Prepared l v s t) :
    byteView (child v s t).mem =
    (byteView (stackMemory .cell s)).write64 (stack s).child (resume (.cell v) s.rip) := by
  simp only [child,entered,p.mem,p.sp,byteView_write64,(dispatch false (.cell v) s.rip).2.2]
  rfl

theorem Prepared.preserved (p : Prepared l v s t) (h : Entry l v s) :
    Layout.StackOnly (stack s) (byteView s.mem) (byteView (child v s t).mem) := by
  rw [p.memory]
  apply (spilled h.space.room).trans
  have valid : (stack s).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid h.space.room)
      (by change 3688 + 8 ≤ 3944; decide)
  exact Layout.StackOnly.of_region valid (Stack.link_in h.space.room)
    (fun q away => Crypto.ARM64.Imported.write64_cells_outside
      (byteView (stackMemory .cell s)) (stack s).child q (resume (.cell v) s.rip) away)

theorem Prepared.savedCount (p : Prepared l v s t) (h : Entry l v s) :
    ((child v s t).mem.readSize .q ((stack s).child + displacement (.cell v))).toNat =
      v.indices.length := by
  have loc : (stack s).child + displacement (.cell v) = (stack s).body + 112#64 := by
    change (stack s).body - 8#64 + 120#64 = _
    bv_omega
  have original := countSlot s
  rw [byteView_read64] at original
  change (byteView (stackMemory .cell s)).read64 ((stack s).body + 112#64) = _ at original
  rw [byteView_read64,p.memory,loc]
  change ((byteView (stackMemory .cell s)).write64 ((stack s).body - 8#64) _
    |>.read64 ((stack s).body + 112#64)).toNat = _
  rw [BitVec.sub_eq_add_neg,StackSlots.other _ _ (-8#64) 112#64 _ (by decide +kernel),original,h.count]
  exact p.accepted.2.2.2.symm

def Prepared.checker (p : Prepared l v s t) (h : Entry l v s)
    (valid : (⟨target (.cell v) s.rip,39⟩ : Region).Valid)
    (align : (stack s).child.toNat % 16 = 8)
    (auth : Authority)
    (code : loaded instructions (target (.cell v) s.rip) (child v s t))
    (fetch : ∀ j < Crypto.Keccak256.byteLength instructions,
      canonical (target (.cell v) s.rip + BitVec.ofNat 64 j) = true ∧
      auth.executable (target (.cell v) s.rip + BitVec.ofNat 64 j))
    (link : canonical (resume (.cell v) s.rip) = true)
    (range : (stackReads (.cell v) (stack s).child).Valid)
    (stackRead : ∀ a, (stackReads (.cell v) (stack s).child).Contains a →
      canonical a = true ∧ auth.readable a)
    (read : ∀ a, l.indices.area.Contains a → canonical a = true ∧ auth.readable a) :
    IndexCheck.X86_64.Entry l.indices (.cell v) s.rip (stack s).child (child v s t) := by
  obtain ⟨_,dest,linkEq⟩ := dispatch false (.cell v) s.rip
  have raw := h.space.transport h.data (p.preserved h)
  have sp : (child v s t).regs.get .rsp = (stack s).child := by
    simp only [child,entered,Regs.get_set_same,p.sp]
    rfl
  refine ⟨p.accepted,raw.data.indicesStored,dest,valid,?_,sp,align,?_,auth,p.live,code,fetch,
    link,?_,p.savedCount h,range,stackRead,read⟩
  · simpa (config := {decide := true}) [child,entered,Regs.get_set_ne] using p.arg
  · rw [sp,byteView_read64,p.memory,StackSlots.same]
  · simp (config := {decide := true}) only [child,entered,Regs.get_set_ne]
    change t.regs.get .rsi = (stack s).body - 8#64 + 120#64
    rw [p.length]
    bv_omega

#print axioms Prepared.instruction
#print axioms Prepared.checker
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance
