import Proofs.BlsG2MulNegX.RISCVRunMul

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000
namespace Crypto.BlsG2MulNegX.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double.RISCV64 (read_slice write_slice)
open Crypto.Baseline (Region)
variable {base : Addr} {c : Invocation base} {s t : CPU}

open Crypto.BlsG2Mul (Holds)
open Crypto.RISCV64.Linked (fragment_replay)
open Crypto.BlsG2Neg.RISCV64 (frameRegion)

theorem NegEntry.saved_frame (h : NegEntry c s) : (frameRegion s).Disjoint (frame c.cpu) := by
  rw [h.stack,frame_eq]
  exact slices_disjoint (stackRegion c.cpu) 2528 224 2752 112 (c.destValid .stack)
    (by decide) (by change 2752+112 ≤ 2864;decide) (by decide) (by decide)

theorem NegEntry.kept (h : NegEntry c s) (p : Addr) (hit : (frame c.cpu).Contains p) :
    ¬(BlsG2Neg.RISCV64.scope (negBase c.cpu.pc) s).exclusive p := by
  rintro (out|stack)
  · rw [h.dst] at out
    exact c.disjoint .neg .stack (by decide) p ⟨out,frame_inside c p hit⟩
  exact h.saved_frame p ⟨stack,hit⟩

theorem NegEntry.positive_kept (h : NegEntry c s) (p : Addr) (hit : (destination c.cpu .pos).Contains p) :
    ¬(BlsG2Neg.RISCV64.scope (negBase c.cpu.pc) s).exclusive p := by
  intro hp
  exact (h.away p hp).elim (fun a => c.disjoint .pos .neg (by decide) p ⟨hit,a⟩)
    (fun a => c.disjoint .pos .stack (by decide) p ⟨hit,a⟩)

structure ExitReady (c : Invocation base) (s : CPU) extends Current c s where
  pc : s.pc = c.cpu.pc+52#64
  sp : s.reg 2 = (frame c.cpu).base
  s0 : s.reg 8 = c.cpu.reg 8
  store : Saved c.cpu s
  status : s.reg 10 = 0#64
  plus : Holds s.mem (pos c.cpu) (positive (inputPoint c.cpu))
  minus : Holds s.mem (neg c.cpu) (negative (inputPoint c.cpu))

theorem neg_cpu (h : NegEntry c s) : (neg_resources c h).cpu = s := rfl
attribute [local irreducible] neg_resources execute first second next finalState

def secondRoute (a : Returned c s) (e : Trace) :=
  negRoute (entry := c.cpu) (neg_resources c a.ready.toNegEntry) e

theorem run_neg (a : Returned c s) : ∃ t e,
    Replay (linkedAt c.cpu) s (nextEvents s ++ e) t ∧ secondRoute a e ∧ ExitReady c t := by
  have h := a.ready
  obtain ⟨v,e,path,route,pc,sp,s0,status,value,unchanged⟩ :=
    neg_path (entry := c.cpu) (neg_resources c h.toNegEntry)
  rw [neg_cpu] at path pc sp s0 value unchanged
  rw [h.src,h.dst] at value
  have ctx := h.advance path (fun p away => unchanged p (fun hit =>
    (h.away p hit).elim (fun u => away ⟨.neg,u⟩) (fun u => away ⟨.stack,u⟩)))
  refine ⟨v,e,a.replay.append path,route,ctx,pc.trans h.link,sp.trans h.sp,s0.trans h.s0,
    ?_,status,?_,neg_output h.positiveValue value⟩
  · intro p hit
    exact (unchanged p (h.kept p hit)).trans (h.store p hit)
  · exact h.positiveValue.preserve (c.destValid .pos) (fun p hit => unchanged p (h.positive_kept p hit))

theorem ExitReady.replay (h : ExitReady c s) :
    Replay (linkedAt c.cpu) s (observations leave s) (finalState s) := by
  unfold finalState
  refine embed_main (fragment_replay (leave_checked c.cpu) h.pc h.placed.main_code h.placed.grants
    (leave_grants s ?_))
  have r := read_slice (h.read_dest .stack) 2752 112 (by decide) (by change 2752+112 ≤ 2864;decide)
  change BlsG2Add.RISCV64.ReadWindow (slice (stackRegion c.cpu) 2752 112) s.mem at r
  rw [← frame_eq] at r
  intro i hi
  rw [show s.reg 2#5 = (frame c.cpu).base from h.sp]
  exact r (8 * i) (by omega) (by change 8 * i + 8 ≤ 112;omega)

#print axioms run_neg
#print axioms ExitReady.replay
end Crypto.BlsG2MulNegX.RISCV64
