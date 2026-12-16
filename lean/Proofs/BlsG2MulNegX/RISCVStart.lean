import Proofs.BlsG2MulNegX.RISCVSetup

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

open Crypto.RISCV64.Linked (fragment_replay)
open Crypto.BlsG2Mul (Holds)

theorem enter_replay (c : Invocation base) :
    Replay (linkedAt c.cpu) c.cpu (observations enter c.cpu) (start c.cpu) := by
  refine embed_main (fragment_replay (enter_checked c.cpu) (by simp [imagesAt])
    c.placed.main_code c.placed.grants (enter_grants c.cpu ?_))
  have w := write_slice ((current c).write .stack) 3312 112 (by decide) (by change 3312+112 ≤ 3424;decide)
  change BlsG2Add.RISCV64.WriteWindow (slice (stackRegion c.cpu) 3312 112) c.cpu.mem at w
  rw [← frame_eq] at w
  intro i hi
  exact w (8 * i) (by omega) (by change 8 * i + 8 ≤ 112;omega)

theorem start_replay (c : Invocation base) :
    Replay (linkedAt c.cpu) c.cpu (startEvents c.cpu) (first c.cpu) := by
  have a := enter_replay c
  have ss := (current c).advance a (by
    intro p hp
    rw [show (start c.cpu).mem = spill c.cpu from (capture c.cpu).2.1]
    exact spill_outside (frame_valid c) p (fun hit => hp ⟨.stack,frame_inside c p hit⟩))
  have b : Replay (linkedAt c.cpu) (start c.cpu) (observations arguments (start c.cpu)) (prepared c.cpu) :=
    embed_main (fragment_replay (arguments_checked c.cpu) (start_pc c.cpu)
      ss.placed.main_code ss.placed.grants ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)
  have ctx := (current c).advance (a.append b) (by
    intro p hp
    have eq : (prepared c.cpu).mem = (start c.cpu).mem := (args_effect (start c.cpu)).2.2.2.2.2.2.1
    rw [eq,show (start c.cpu).mem = spill c.cpu from (capture c.cpu).2.1]
    exact spill_outside (frame_valid c) p (fun hit => hp ⟨.stack,frame_inside c p hit⟩))
  exact (a.append b).append (embed_main (fragment_replay (mulJump_checked c.cpu) (prepared_pc c.cpu)
    ctx.placed.main_code ctx.placed.grants ⟨rfl,trivial⟩))

attribute [local irreducible] execute start prepared first next second finalState

structure FirstReady (c : Invocation base) (s : CPU) extends MulEntry c s where
  s0 : s.reg 8 = c.cpu.reg 8
  s1 : s.reg 9 = pos c.cpu
  s2 : s.reg 18 = neg c.cpu
  store : Saved c.cpu s

theorem start_regs (s : CPU) :
    (start s).reg 2 = (frame s).base ∧ (start s).reg 8 = s.reg 8 ∧
    (start s).reg 10 = point s ∧ (start s).reg 11 = pos s ∧ (start s).reg 12 = neg s := by
  have eq : (start s).regs = (s.put 2 (s.reg 2-112#64)).regs := by
    unfold start
    exact (capture s).1
  simp (config := {decide := true}) [point,pos,neg,frame,CPU.reg,eq,CPU.put]

theorem first_ready (c : Invocation base) : FirstReady c (first c.cpu) := by
  have j : JumpEffect (prepared c.cpu) (first c.cpu) (mulBase c.cpu.pc) (c.cpu.pc+44#64) := by
    unfold first
    exact mul_jump _ (prepared_pc c.cpu)
  have a := args_effect (start c.cpu)
  have z : prepared c.cpu = execute arguments (start c.cpu) := by unfold prepared;rfl
  rw [← z] at a
  obtain ⟨s1,s2,src,key,dst,sp,mem,_⟩ := a
  obtain ⟨stack,keep,x,y,w⟩ := start_regs c.cpu
  have cells : (first c.cpu).mem = spill c.cpu := j.mem.trans (mem.trans (by unfold start;exact (capture c.cpu).2.1))
  have ctx := (current c).advance (start_replay c) (by
    intro p hp
    rw [cells]
    exact spill_outside (frame_valid c) p (fun hit => hp ⟨.stack,frame_inside c p hit⟩))
  refine ⟨⟨ctx,j.target,j.ret,j.sp.trans (sp.trans stack),j.src.trans (src.trans x),?_,
    j.dst.trans (dst.trans y)⟩,?_,j.s1.trans (s1.trans y),j.s2.trans (s2.trans w),?_⟩
  · refine j.key.trans (key.trans ?_)
    rw [start_pc,BitVec.add_assoc];rfl
  · rw [j.s0,z,args_s0,keep]
  · intro p _;rw [cells]

#print axioms start_replay
#print axioms first_ready
end Crypto.BlsG2MulNegX.RISCV64
