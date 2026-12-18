import Proofs.BlsSimpleSwu.X86Denominator
import Proofs.BlsG2Double.ZeroWords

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
open Crypto.BlsG2Double (zero_reduce)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

def special (origin : Cpu) := zeroTest (denominator (scaled (parameter origin)))
def route (zero : Bool) : Nat := if zero then 208 else 285
def decided (s : Cpu) := execute scan s

structure Decision (base : Val) (origin current : Cpu) : Prop extends
    LocalState base origin current (route (special origin)) where
  scale : value origin current (.work 1) = scaled (parameter origin)
  value : value origin current (.work 3) = denominator (scaled (parameter origin))

theorem zero_condition (s : Cpu) :
    zeroOr s = 0 ↔ zeroTest (readFp2 (byteView s.mem) (s.regs.get .rsp + 288#64)).values = true := by
  have orZero (a b : BitVec 64) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := BitVec.or_eq_zero_iff
  simp only [zeroOr, orZero, zero_reduce, zeroTest, Bool.and_eq_true,
    beq_iff_eq, BlsFp2Add.Coefficients.values]


theorem LocalState.unchanged_step (h : LocalState base a s off) {next : Nat}
    (pc : t.rip = base + BitVec.ofNat 64 next) (live : t.ms = none)
    (stack : t.regs.get .rsp = s.regs.get .rsp) (out : t.regs.get .rbx = s.regs.get .rbx)
    (input : t.regs.get .rbp = s.regs.get .rbp) (table : t.regs.get .r12 = s.regs.get .r12)
    (mem : t.mem = s.mem) : LocalState base a t next := by
  refine ⟨⟨pc,live,stack.trans h.cursor.stack,out.trans h.cursor.outputPointer,
    input.trans h.cursor.inputPointer,table.trans h.cursor.table⟩, ?_, ?_⟩
  · rw [mem]; exact h.saved
  · rw [mem]; exact h.frame

theorem decide_path (c : Initial fast base) (h : Denominator base c.cpu s) :
    Path fast base c.authority s (scanEvents (base + 109#64) (workingStack c.cpu)) (decided s) ∧
    Decision base c.cpu (decided s) := by
  have read : ScanReads c.authority s := by
    have a := c.scanRead
    simp (config := {decide := true}) only [ScanReads,source,Regs.get_set_ne,Regs.get_set_same,h.cursor.stack] at a ⊢
    exact a
  obtain ⟨run,a⟩ := scan_replay fast s h.cursor.pc h.cursor.live (h.toLocalState.loaded c.gate) c.gate.code read c.normal
  rw [h.cursor.stack] at run
  have zero : zeroOr s = 0 ↔ special c.cpu = true := by
    rw [zero_condition, h.cursor.stack, special, ← h.value]
    rfl
  have pc : (decided s).rip = base + BitVec.ofNat 64 (route (special c.cpu)) := by
    rw [decided, a.pc, h.cursor.pc, if_congr zero rfl rfl]
    cases special c.cpu <;> simp [route, BitVec.add_assoc]
  refine ⟨.wrapper run,h.toLocalState.unchanged_step pc a.live
    (a.kept _ (by decide) (by decide)) (a.kept _ (by decide) (by decide))
    (a.kept _ (by decide) (by decide)) (a.kept _ (by decide) (by decide)) a.memory, ?_, ?_⟩
  · unfold value decided; rw [a.memory]; exact h.scale
  · unfold value decided; rw [a.memory]; exact h.value

def decisionSteps (fast : Bool) := denominatorSteps fast + 28

theorem paired_decision (a b : Initial fast base) (same : SamePublic a.cpu b.cpu) :
    ∃ ev sa sb, ev.length ≤ decisionSteps fast ∧
      Path fast base a.authority a.cpu ev sa ∧ Path fast base b.authority b.cpu ev sb ∧
      Decision base a.cpu sa ∧ Decision base b.cpu sb := by
  obtain ⟨ev,x,y,len,pa,pb,ha,hb⟩ := paired_denominator a b same
  obtain ⟨left,da⟩ := decide_path a ha
  obtain ⟨right,db⟩ := decide_path b hb
  rw [← same.work] at right
  refine ⟨_,_,_,?_,pa.append left,pb.append right,da,db⟩
  rw [List.length_append]
  exact Nat.add_le_add_right len 28

#print axioms zero_condition
#print axioms LocalState.unchanged_step
#print axioms decide_path
#print axioms paired_decision

end Crypto.BlsSimpleSwu.X86_64
