import Proofs.BlsG2InSubgroup.ARMRequest
import Proofs.BlsG2InSubgroup.ARMPrefix

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)
open Crypto.BlsG2MulNegX.ARM64 (Platform)

variable {base : Word} {c : Invocation base} {s u v : State} {e f : Trace} {n : Site}

def depth (i : Nat) : Word := if i ≤ 1 then 672#64 else 960#64

theorem provision_sp (n : Site) (s : State) (p : Word) (sp : s.sp = p - depth n.val) :
    (provision (op n) s).sp = p - BitVec.ofNat 64 (reserveSize (op n).callee) := by
  rcases n with ⟨_ | _ | _ | n,lt⟩
  · exact sp
  · change s.sp-288#64 = p-960#64
    change s.sp = p-672#64 at sp
    rw [sp]; bv_omega
  · exact sp
  · omega

theorem depth_next : ∀ n : Site, BitVec.ofNat 64 (reserveSize (op n).callee) = depth (n.val+1) := by
  decide +kernel

structure Cursor (c : Invocation base) (i : Nat) (s : State) (e : Trace) : Prop where
  path : LinkedExecution base c.cpu e s
  outside : ∀ p, ¬(scopeAt base c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p
  pc : s.pc = atIndex base i
  stack : s.sp = c.cpu.sp - depth i
  flag : s.readReg64 .x22 = c.cpu.readReg64 .x1
  live : s.status = .Running
  frameEq : ∀ p, (frame c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p
  platform : Platform c.cpu s
  bankEq : bank s = loc c.cpu
  values : Tracks (loc c.cpu) (inputPoint c.cpu) i s.mem

theorem initial (c : Invocation base) :
    Cursor c 0 (runDecoded start c.cpu) (decodedEvents start c.cpu) := by
  have x := start_effect _ c.aligned c.frame_aligned c.saves
  have live := x.live.trans c.live
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simp [c.pc]
  have path := fragment boundary.1 pc (c.code .wrapper) live
  refine ⟨path,?_,?_,x.stack,x.flag,live,?_,start_frame _,?_,begin_tracking ?_⟩
  · intro p hp
    rw [x.memory]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.frame_valid p
      (fun hit => hp (.inl (c.frame_inside p hit))))
  · rw [x.pc,c.pc];rfl
  · intro p _;rw [x.memory]
  · simp only [bank,loc,x.src,x.work,x.dst]
  · refine c.canonical.holds.preserve (c.layout.valid .input) ?_
    intro p hit
    rw [x.memory]
    have away : ¬(frame c.cpu).Contains p := fun hf => c.savedApart .input p ⟨hf,hit⟩
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.frame_valid p away)

structure Stage (c : Invocation base) (n : Site) (u : State) (e : Trace) : Prop where
  path : LinkedExecution base c.cpu e u
  nested : Nested c u (op n).callee
  link : u.readReg64 .lr = atIndex base (n.val+1)
  args : Args (loc c.cpu) u (op n)
  frameEq : ∀ p, (frame c.cpu).Contains p → u.mem.cells p = (frameMem c.cpu 96#64).cells p
  flag : u.readReg64 .x22 = c.cpu.readReg64 .x1
  platform : Platform c.cpu u
  bankEq : bank u = loc c.cpu
  values : Tracks (loc c.cpu) (inputPoint c.cpu) n.val u.mem

theorem stage_of_ready (a : Cursor c n.val s e) (b : Ready base n s u) :
    Stage c n u (e ++ prefixEvents n s) := by
  have run := a.path.append b.path
  have nest : Nested c u (op n).callee :=
    ⟨stable run (by rw [b.memory];exact a.outside),b.pc,b.live,b.stack.trans (provision_sp n s _ a.stack),
      by rw [b.link];exact return_aligned c n⟩
  refine ⟨run,nest,b.link,?_,?_,b.flag.trans a.flag,a.platform.trans b.platform,?_,?_⟩
  · rw [←a.bankEq];exact b.args
  · rw [b.memory];exact a.frameEq
  · rw [←a.bankEq];simp only [bank,b.src,b.work,b.dst]
  · rw [b.memory];exact a.values

theorem Cursor.stage (a : Cursor c n.val s e) :
    Stage c n (prepare n s) (e ++ prefixEvents n s) :=
  stage_of_ready a (ready n a.pc (a.path.keeps_code (c.code .wrapper)) a.live)

theorem Stage.next (a : Stage c n u e) (b : Outcome base (op n).callee u v f) :
    Cursor c (n.val+1) v (e ++ f) := by
  have r := b.caller
  refine ⟨a.path.append b.path,?_,r.pc.trans a.link,by rw [r.stack,a.nested.sp,depth_next],r.flag.trans a.flag,r.live,?_,
    a.platform.trans r.platform,?_,?_⟩
  · intro p hp
    refine Eq.trans (b.frame p (fun hs => hp (.inl (a.nested.inside p hs))) ?_) (a.nested.outside p hp)
    intro w
    obtain ⟨i,hi,here⟩ := (args_locations a.args).written w
    have safe : ∀ j : Site, (op j).writes .input = false := by decide +kernel
    have ne : i ≠ .input := by intro eq; rw [eq,safe] at hi; contradiction
    exact hp (.inl (c.inStack i ne p here))
  · intro p hit
    refine Eq.trans (b.frame p (fun hs => a.nested.away p ⟨hs,hit⟩) ?_) (a.frameEq p hit)
    intro w
    obtain ⟨i,_,here⟩ := (args_locations a.args).written w
    exact c.savedApart i p ⟨hit,here⟩
  · rw [←a.bankEq];simp only [bank,r.src,r.work,r.dst]
  · exact b.progress a.args a.values c.layout.valid c.layout.apart
      (fun i safe p hit => a.nested.safe i safe p hit.symm)

#print axioms Stage.next
end Crypto.BlsG2InSubgroup.ARM64
