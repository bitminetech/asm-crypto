import Proofs.BlsSimpleSwu.X86Orient

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_word frame_saved_memory)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

def returned (ok : Bool) (s : Cpu) := execute (ReturnLane ok) s

structure Returned (ok : Bool) (origin s : Cpu) : Prop where
  value : (returned ok s).regs.get .rax = if ok then 0#64 else 10#64
  pc : (returned ok s).rip = origin.mem.readSize .q (origin.regs.get .rsp)
  live : (returned ok s).ms = none
  stack : (returned ok s).regs.get .rsp = origin.regs.get .rsp + 8#64
  saved : ∀ i, (returned ok s).regs.get (Crypto.X86_64.savedReg i) = origin.regs.get (Crypto.X86_64.savedReg i)
  memory : (returned ok s).mem = s.mem

theorem OutputState.link_eq (c : Finishing fast base) (h : OutputState base c.cpu s off) :
    s.mem.readSize .q (s.regs.get .rsp + 888#64 + 48#64) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
  rw [h.cursor.stack,workingStack,BitVec.add_assoc,show 888#64 + 48#64 = 936#64 from rfl,BitVec.sub_add_cancel]
  apply Mem.readN_congr
  intro j hj
  have hit := caller_region_contains_offset _ c.linkValid j hj
  exact h.frame _ (fun m => c.linkFrame _ ⟨hit,m⟩) (fun m => c.linkOutput _ ⟨hit,m⟩)

theorem OutputState.exit_result (c : Finishing fast base) (h : OutputState base c.cpu s off) (ok : Bool) :
    Returned ok c.cpu s := by
  have target : canonical (s.mem.readSize .q (s.regs.get .rsp + 888#64 + 48#64)) = true := by
    rw [h.link_eq c]; exact c.returnPC
  obtain ⟨status,sp,pc,mem,live⟩ := return_effect ok s h.cursor.live target
  refine ⟨status,pc.trans (h.link_eq c),live,?_,?_,mem⟩
  · rw [returned,sp,h.cursor.stack,workingStack]; bv_omega
  · intro i
    have saved : s.regs.get .rsp + 888#64 = savedBase c.cpu := by
      rw [h.cursor.stack,workingStack,savedBase]; bv_omega
    rw [returned,return_saved ok s h.cursor.live target,saved]
    have word := frame_saved_word .key c.cpu i
    rw [frame_saved_memory, ← (capture_effect _ c.live).memory] at word
    refine Eq.trans ?_ word
    apply Mem.readN_congr
    intro j hj
    apply h.saved
    have good : (saveArea c.cpu).Valid := regionSlice_valid _ 2312 48 c.gate.geometry.valid
      (by change _ ≤ 2360; decide)
    rw [save_region] at good ⊢
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply caller_region_contains_offset _ good
    change j < 8 at hj
    change _ < 48
    omega

theorem exit_pair (a b : Finishing fast base) (same : SamePublic a.cpu b.cpu) (ok : Bool)
    (ha : OutputState base a.cpu s (returnOffset ok)) (hb : OutputState base b.cpu t (returnOffset ok)) :
    ∃ ev, ev.length = 9 ∧ Path fast base a.authority s ev (returned ok s) ∧
      Path fast base b.authority t ev (returned ok t) ∧ Returned ok a.cpu s ∧ Returned ok b.cpu t := by
  obtain ⟨ev,pa,pb,n⟩ := profile_return_paired fast ok s t ha.cursor.pc hb.cursor.pc (ha.loaded a) (hb.loaded b)
    a.gate.code b.gate.code ha.cursor.live hb.cursor.live
    (by rw [ha.link_eq a]; exact a.returnPC) (by rw [hb.link_eq b]; exact b.returnPC)
    (ha.cursor.stack.trans (same.work.trans hb.cursor.stack.symm))
    (return_grants _ ok s ha.cursor.live (by rw [ha.cursor.stack]; exact a.pops))
    (return_grants _ ok t hb.cursor.live (by rw [hb.cursor.stack]; exact b.pops))
  exact ⟨ev,n,.wrapper pa,.wrapper pb,ha.exit_result a ok,hb.exit_result b ok⟩

#print axioms OutputState.link_eq
#print axioms OutputState.exit_result
#print axioms exit_pair

end Crypto.BlsSimpleSwu.X86_64
