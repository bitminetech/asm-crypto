import Proofs.BlsG2InSubgroup.ARMLinked
import Proofs.BlsG2InSubgroup.ARMSetup
import Proofs.BlsG2InSubgroup.Effects
import Proofs.AES128CTR.ARM64Registers

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.Baseline (Region)
open Crypto.BlsG2Double (pointRegion)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.BlsG2Mul (Holds)

abbrev Trace := List InstructionObservation

def usage : Callee → Nat
  | .signed => 3360
  | .psi => 1936
  | .double => 896
  | .psi2 => 1840
  | .neg => 96
  | .add => 2592

theorem within : ∀ k, usage k ≤ 3360 := by
  intro k; cases k <;> decide

structure Returned (s t : State) : Prop where
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running
  platform : RegisterFrame (fun i => i == 18) s t
  src : t.readReg64 .x20 = s.readReg64 .x20
  work : t.readReg64 .x21 = s.readReg64 .x21
  flag : t.readReg64 .x22 = s.readReg64 .x22
  dst : t.readReg64 .x19 = s.readReg64 .x19

structure Outcome (base : Word) (k : Callee) (s t : State) (events : Trace) : Prop where
  path : LinkedExecution base s events t
  caller : Returned s t
  value : Value s.mem t.mem (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) k
  frame : ∀ p, ¬(stackRegion s.sp (usage k)).Contains p →
    ¬Writes (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) p k →
    t.mem.cells p = s.mem.cells p

structure Public (k : Callee) (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  link : s.readReg64 .lr = t.readReg64 .lr
  x : s.readReg64 .x0 = t.readReg64 .x0
  y : k ≠ .psi2 → s.readReg64 .x1 = t.readReg64 .x1
  z : k = .signed ∨ k = .add → s.readReg64 .x2 = t.readReg64 .x2

theorem public_args {l : Locations} {s t : State} {o : Op}
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (link : s.readReg64 .lr = t.readReg64 .lr)
    (x : Args l s o) (y : Args l t o) : Public o.callee s t := by
  cases o <;> simp only [Args,Op.callee] at x y ⊢
  all_goals
    refine ⟨pc,stack,link,?_,?_,?_⟩
    all_goals simp_all

theorem args_locations {l : Locations} {s : State} {o : Op} (h : Args l s o) :
    Arguments l (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) o := by
  cases o <;> exact h

theorem Outcome.progress {base : Word} {n : Site} {s t : State} {e : Trace} {l : Locations}
    {p : EthLib.Cryptography.Bls.G2} (h : Outcome base (op n).callee s t e)
    (a : Args l s (op n)) (tr : Tracks l p n.val s.mem)
    (valid : ∀ i, (pointRegion (l i)).Valid)
    (apart : ∀ i j, i ≠ j → (pointRegion (l i)).Disjoint (pointRegion (l j)))
    (space : ∀ i, ((op n).callee = .signed → i ≠ .result) → (pointRegion (l i)).Disjoint (stackRegion s.sp (usage (op n).callee))) :
    Tracks l p (n.val+1) t.mem := by
  refine tr.advance valid ((args_locations a).updated tr h.value ?_)
  intro i safe notWritten addr here
  refine h.frame addr (fun hf => space i safe addr ⟨here,hf⟩) ?_
  intro written
  obtain ⟨j,yes,there⟩ := (args_locations a).written written
  have ne : i ≠ j := by intro bad; subst j; simp [notWritten] at yes
  exact apart i j ne addr ⟨here,there⟩

#print axioms Outcome.progress
end Crypto.BlsG2InSubgroup.ARM64
