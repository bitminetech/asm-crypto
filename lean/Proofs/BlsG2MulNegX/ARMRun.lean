import Proofs.BlsG2MulNegX.ARMNegResources
import Proofs.BlsG2MulNegX.ARMChildren
import Proofs.BlsG2MulNegX.ARMPlatform
import Proofs.BlsG2MulNegX.ARMTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
namespace Crypto.BlsG2MulNegX.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Mul (Holds)
open Crypto.BlsG2Neg.ARM64 (inputAddress outputAddress)
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents)

variable {base : Word} {c : Invocation base} {s u v w : State} {e f : Trace}

structure Protected (c : Invocation base) (s : State) : Prop where
  outside : ∀ p, ¬(scopeAt base c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p
  frameEq : ∀ p, (frame c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p

theorem mul_protected (h : FirstCall base c.cpu u)
    (same : ∀ p, ¬(BlsG2Mul.ARM64.scopeAt (mulBase base) u).exclusive p → v.mem.cells p = u.mem.cells p) :
    Protected c v := by
  have dst : BlsG2Mul.ARM64.output u = pos c.cpu := h.dst
  constructor
  · intro p away
    refine (same p ?_).trans (c.outside_frame h p (fun hit => away ⟨.stack,c.frame_inside p hit⟩))
    rintro (a|a)
    · rw [dst] at a; exact away ⟨.pos,a⟩
    · exact away ⟨.stack,mul_inside (c := c) h p a⟩
  · intro p hit
    refine (same p ?_).trans (by rw [h.memory])
    rintro (a|a)
    · rw [dst] at a; exact c.disjoint .stack .pos (by decide) p ⟨c.frame_inside p hit,a⟩
    · exact mul_frame (c := c) h p ⟨a,hit⟩

theorem neg_protected (h : NegReady c u) (prev : Protected c u)
    (same : ∀ p, ¬(BlsG2Neg.ARM64.scope (negBase base) u).exclusive p → v.mem.cells p = u.mem.cells p) :
    Protected c v ∧ Holds v.mem (pos c.cpu) (positive (inputPoint c.cpu)) := by
  refine ⟨⟨?_,?_⟩,h.point.preserve (n := v.mem) (c.destValid .pos) ?_⟩
  · intro p away
    refine (same p ?_).trans (prev.outside p away)
    rintro (a|a)
    · rw [h.dst] at a; exact away ⟨.neg,a⟩
    · exact away ⟨.stack,h.inside p a⟩
  · intro p hit
    refine (same p ?_).trans (prev.frameEq p hit)
    rintro (a|a)
    · rw [h.dst] at a; exact c.disjoint .stack .neg (by decide) p ⟨c.frame_inside p hit,a⟩
    · exact h.away p ⟨a,hit⟩
  · intro p hit
    refine same p ?_
    rintro (a|a)
    · rw [h.dst] at a; exact c.disjoint .pos .neg (by decide) p ⟨hit,a⟩
    · exact c.disjoint .stack .pos (by decide) p ⟨h.inside p a,hit⟩

def firstPhase (s v : State) (e : Trace) := (headEvents s ++ e) ++ middleEvents v

structure Mid (c : Invocation base) (v w : State) (e : Trace) : Prop where
  path : LinkedExecution base c.cpu (firstPhase c.cpu v e) w
  platform : Platform c.cpu w
  protect : Protected c w
  returned : v.pc = base+48#64
  stack : v.sp = c.cpu.sp-96#64
  ready : NegReady c w
  route : ∃ u, ∃ h : FirstCall base c.cpu u, mulRoute (base := base) (mul_resources c h) e

theorem continue_neg (h : FirstCall base c.cpu u) (platform : Platform c.cpu u)
    (run : LinkedExecution base u e v)
    (route : mulRoute (base := base) (mul_resources c h) e)
    (r : Resumed u v) (value : Holds v.mem (BlsG2Mul.ARM64.output u)
      (BlsG2Mul.reference (BlsG2Mul.ARM64.inputScalar u) (BlsG2Mul.ARM64.inputPoint u)))
    (protect : Protected c v) : Mid c v (second v) e := by
  have pc := r.caller.returns.trans h.link
  have path := h.path.append run
  have j := enter_neg pc r.caller.live (path.keeps_code (c.code .wrapper))
  have path' := path.append j.path
  have keep : Protected c (second v) :=
    ⟨fun p a => by rw [j.memory];exact protect.outside p a,
      fun p a => by rw [j.memory];exact protect.frameEq p a⟩
  have stack := r.caller.stack.trans h.stack
  refine ⟨path', (platform.trans (platform_of_reg r.platform)).trans (second_frame v),
    keep,pc,stack,⟨stable path' keep.outside,j.pc,j.link,j.stack.trans stack,j.live,?_,?_,?_⟩,⟨u,h,route⟩⟩
  · exact j.src.trans ((r.caller.saved 2).trans h.pos)
  · exact j.dst.trans ((r.caller.saved 3).trans h.neg)
  · have dst : BlsG2Mul.ARM64.output u = pos c.cpu := h.dst
    have all := mul_inputs (c := c) h
    rw [dst,all.1,all.2.1] at value
    rw [j.memory]
    exact value

theorem run_mul (c : Invocation base) : ∃ v w e, Mid c v w e := by
  obtain ⟨v,e,path,route,r,value,same⟩ := mul_path (base := base) (mul_resources c c.entry)
  exact ⟨v,_,e,continue_neg (c := c) (v := v) c.entry (first_frame c.cpu) path route r value
    (mul_protected (c := c) (v := v) c.entry same)⟩

#print axioms run_mul
end Crypto.BlsG2MulNegX.ARM64
