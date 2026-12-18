import Proofs.BlsSimpleSwu.RISCVDenominator
import Proofs.BlsG2Double.ZeroWords

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsG2Double (zero_reduce)
open Crypto.BlsFp6Neg (readFp2)

variable {base : Addr} {s t : CPU}

def special (origin : CPU) := zeroTest (denominator (scaled (parameter origin)))
def route (zero : Bool) : Nat := if zero then 134 else 168
def decided (s : CPU) := execute scanTest (scanned s)

structure Decision (base : Addr) (origin current : CPU) : Prop extends
    LocalState base origin current (route (special origin)) where
  scale : read (layout origin) current.mem (.work 1) = scaled (parameter origin)
  value : read (layout origin) current.mem (.work 3) = denominator (scaled (parameter origin))

theorem zero_condition (s : CPU) :
    zeroOr s = 0 ↔ zeroTest (readFp2 s.mem (s.reg 2#5 + 288#64)).values = true := by
  have orZero (a b : BitVec 64) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := BitVec.or_eq_zero_iff
  simp only [zeroOr, orZero, zero_reduce, zeroTest, Bool.and_eq_true,
    beq_iff_eq, BlsFp2Add.Coefficients.values]

private theorem skip (u : CPU) : (execute scanTest u).mem = u.mem ∧
    (∀ r, (execute scanTest u).reg r = u.reg r) ∧
    (execute scanTest u).pc = u.pc + (if u.reg 5#5 = 0 then 4#64 else 38#64) := by
  rw [route_zero]
  refine ⟨rfl, fun _ => rfl, ?_⟩
  split <;> rfl

theorem decide_path (c : Invocation base) (h : Denominator base c.cpu s) :
    Decision base c.cpu (decided s) := by
  have a := scan_effect s
  have zero : (scanned s).reg 5#5 = 0 ↔ special c.cpu = true := by
    rw [a.reduced, zero_condition, h.cursor.stack, special, ← h.value]
    rfl
  have fact := skip (scanned s)
  have keep (r : BitVec 5) : (decided s).reg r = (scanned s).reg r := fact.2.1 r
  have mem : (decided s).mem = s.mem := fact.1.trans a.memory
  have pc : (decided s).pc = base + BitVec.ofNat 64 (route (special c.cpu)) := by
    rw [decided, fact.2.2, a.pc, h.cursor.pc, if_congr zero rfl rfl]
    cases special c.cpu <;> simp [route, BitVec.add_assoc]
  have next : Cursor base c.cpu (decided s) (route (special c.cpu)) :=
    ⟨pc, (keep _).trans (a.stack.trans h.cursor.stack),
      (keep _).trans (a.output.trans h.cursor.outputPointer),
      (keep _).trans (a.input.trans h.cursor.inputPointer),
      (keep _).trans (a.table.trans h.cursor.table)⟩
  refine ⟨h.toLocalState.advance (c := c) next ?_ ?_ ?_, ?_, ?_⟩
  · intro p; rw [mem]
  · rw [mem]; exact fun _ _ x => x
  · intro p _; rw [mem]
  · rw [mem]; exact h.scale
  · rw [mem]; exact h.value

def decisionSteps := denominatorSteps + 64

theorem paired_decision (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ ev sa sb, ev.length ≤ decisionSteps ∧
      Path a.cpu a.cpu ev sa ∧ Path b.cpu b.cpu ev sb ∧
      Decision base a.cpu sa ∧ Decision base b.cpu sb := by
  obtain ⟨ev,x,y,len,pa,pb,ha,hb⟩ := paired_denominator a b same
  have stack : x.reg 2#5 = y.reg 2#5 :=
    ha.cursor.stack.trans ((congrArg (· - 992#64) same.stack).trans hb.cursor.stack.symm)
  obtain ⟨trace,count,left,right⟩ := scan_paired x y ha.cursor.pc hb.cursor.pc
    (ha.context.wrapper (c := a)) (hb.context.wrapper (c := b))
    (ha.context.executable (c := a)) (hb.context.executable (c := b)) stack
    (scan_reads (c := a) ha.toLocalState) (scan_reads (c := b) hb.toLocalState)
  refine ⟨_,_,_,?_,pa.append (wrapper_path a left ha.context),pb.append (wrapper_path b right hb.context),
    decide_path a ha,decide_path b hb⟩
  rw [List.length_append, count]
  exact Nat.add_le_add_right len _

#print axioms zero_condition
#print axioms decide_path
#print axioms paired_decision

end Crypto.BlsSimpleSwu.RISCV64
