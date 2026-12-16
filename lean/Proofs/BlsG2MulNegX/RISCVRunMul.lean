import Proofs.BlsG2MulNegX.RISCVStart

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
open Crypto.BlsG2Mul.Standard.RISCV64 (inputScalar scalarPtr)
open Crypto.RISCV64.Linked (fragment_replay)
open EthLib.Cryptography.Bls (blsX)

theorem MulEntry.saved_frame (h : MulEntry c s) :
    (BlsG2Mul.Standard.RISCV64.stackRegion s).Disjoint (frame c.cpu) := by
  rw [h.stack,frame_eq]
  exact slices_disjoint (stackRegion c.cpu) 0 3312 3312 112 (c.destValid .stack)
    (by decide) (by change 3312+112 ≤ 3424;decide) (by decide) (by decide)

theorem MulEntry.exclusive (h : MulEntry c s) (p : Addr)
    (hit : (BlsG2Mul.Standard.RISCV64.scopeAt s).exclusive p) : (scopeAt c.cpu).exclusive p := by
  rcases hit with out | stack
  · rw [h.inputs.2.2] at out
    exact ⟨.pos,out⟩
  · exact ⟨.stack,h.inside p stack⟩

theorem MulEntry.kept (h : MulEntry c s) (p : Addr) (hit : (frame c.cpu).Contains p) :
    ¬(BlsG2Mul.Standard.RISCV64.scopeAt s).exclusive p := by
  rintro (out|stack)
  · rw [h.inputs.2.2] at out
    exact c.disjoint .pos .stack (by decide) p ⟨out,frame_inside c p hit⟩
  exact h.saved_frame p ⟨stack,hit⟩

theorem MulEntry.value (h : MulEntry c s) :
    BlsG2Mul.Standard.RISCV64.inputPoint s = inputPoint c.cpu ∧ inputScalar s = blsX := by
  unfold BlsG2Mul.Standard.RISCV64.inputPoint inputScalar scalarPtr
  rw [h.inputs.1,h.key]
  exact ⟨h.input.decode_eq,h.scalar⟩

structure Returned (c : Invocation base) (v : CPU) extends Current c v where
  pc : v.pc = c.cpu.pc+44#64
  sp : v.reg 2 = (frame c.cpu).base
  s0 : v.reg 8 = c.cpu.reg 8
  s1 : v.reg 9 = pos c.cpu
  s2 : v.reg 18 = neg c.cpu
  store : Saved c.cpu v
  value : Holds v.mem (pos c.cpu) (positive (inputPoint c.cpu))

theorem mul_cpu (h : MulEntry c s) : (mul_resources c h).cpu = s := by
  rfl

attribute [local irreducible] execute first next second mul_resources

def firstRoute (c : Invocation base) (e : Trace) :=
  mulRoute (entry := c.cpu) (mul_resources c (first_ready c).toMulEntry) e

theorem run_mul (c : Invocation base) : ∃ v e,
    Replay (linkedAt c.cpu) c.cpu (startEvents c.cpu ++ e) v ∧ firstRoute c e ∧ Returned c v := by
  have h := first_ready c
  obtain ⟨v,e,path,route,ret,_,value,unchanged⟩ :=
    mul_path (entry := c.cpu) (mul_resources c h.toMulEntry)
  rw [mul_cpu] at path ret value unchanged
  rw [h.value.1,h.value.2,h.inputs.2.2] at value
  have ctx := h.advance path (fun p away => unchanged p (fun hit => away (h.exclusive p hit)))
  refine ⟨v,e,(start_replay c).append path,route,ctx,ret.pc.trans h.link,ret.sp.trans h.sp,
    (ret.saved 1).trans h.s0,(ret.saved 2).trans h.s1,(ret.saved 3).trans h.s2,?_,value⟩
  intro p hit
  exact (unchanged p (h.kept p hit)).trans (h.store p hit)

theorem Returned.next_pc (a : Returned c s) : (next s).pc = c.cpu.pc+48#64 := by
  have pc : (next s).pc = s.pc+4#64 := by unfold next; exact (mid_effect s).1
  rw [pc,a.pc,BitVec.add_assoc];rfl

theorem Returned.replay (a : Returned c s) :
    Replay (linkedAt c.cpu) s (nextEvents s) (second s) := by
  have b : Replay (linkedAt c.cpu) s (observations middle s) (next s) := by
    unfold next
    exact embed_main (fragment_replay (middle_checked c.cpu) a.pc a.placed.main_code a.placed.grants
      ⟨rfl,rfl,trivial⟩)
  have eq : (next s).mem = s.mem := by unfold next;exact (mid_effect s).2.2.2.2.2
  have ctx := a.advance b (by intro p _;rw [eq])
  unfold second
  exact b.append (embed_main (fragment_replay (negJump_checked c.cpu) a.next_pc
    ctx.placed.main_code ctx.placed.grants ⟨rfl,trivial⟩))

structure SecondReady (c : Invocation base) (s : CPU) extends NegEntry c s where
  s0 : s.reg 8 = c.cpu.reg 8
  store : Saved c.cpu s

theorem Returned.ready (a : Returned c s) : SecondReady c (second s) := by
  have j : JumpEffect (next s) (second s) (negBase c.cpu.pc) (c.cpu.pc+52#64) := by
    unfold second
    exact neg_jump _ a.next_pc
  have m := mid_effect s
  rw [show execute middle s = next s by unfold next;rfl] at m
  obtain ⟨_,sp,x,y,z,mem⟩ := m
  have eq := j.mem.trans mem
  have ctx := a.advance a.replay (by intro p _;rw [eq])
  refine ⟨⟨ctx,j.target,j.ret,j.sp.trans (sp.trans a.sp),j.src.trans (y.trans a.s1),
    j.key.trans (z.trans a.s2),?_⟩,j.s0.trans (x.trans a.s0),?_⟩
  · rw [eq];exact a.value
  · intro p hp;rw [eq];exact a.store p hp

#print axioms run_mul
#print axioms Returned.ready
end Crypto.BlsG2MulNegX.RISCV64
