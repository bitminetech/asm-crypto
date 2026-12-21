import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketFlip
import Proofs.KzgG1Fft.RISCVAddRun

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.Kzg.VerifyImpl.RISCV64 (cycleEvents)

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {a : Values}

open Crypto.BlsG1Double (readPoint pointValue)
open Crypto.BlsMillerLoop (Stack Within)

def addition (last : Bool) : Child := if last then .sum else .subtract
def left (r : Region) (last : Bool) :=
  if last then Assembly.pairs r + 728#64 else (slot r 268560 144).base
def right (r : Region) (last : Bool) :=
  if last then (slot r 268848 144).base else Assembly.pairs r + 584#64
def output (r : Region) (last : Bool) :=
  if last then Assembly.pairs r + 440#64 else Assembly.pairs r + 728#64
def outputSlot (r : Region) (last : Bool) :=
  if last then slot r 269432 144 else slot r 269720 144

variable {p : Address} {last : Bool}
attribute [local irreducible] args

theorem Here.addArgs (h : Here c (addition last) l v p s) :
    let t := entered c (addition last) s
    t.reg 10 = left (l.scratch v) last ∧
    t.reg 11 = right (l.scratch v) last ∧
    t.reg 12 = output (l.scratch v) last := by
  obtain ⟨_,_,_,_,_,_,_,a,b,d⟩ := launch_regs c (addition last) (args (addition last) s)
  dsimp only [entered]
  rw [a,b,d]
  unfold args
  cases last
  · obtain ⟨_,_,_,_,u,w,z⟩ := subtractArgs_effect s
    rw [h.bank.work,BitVec.add_assoc] at u
    rw [h.packet] at w z
    exact ⟨u,w,z⟩
  · obtain ⟨_,_,_,_,u,w,z⟩ := sumArgs_effect s
    rw [h.bank.work,BitVec.add_assoc] at w
    rw [h.packet] at u z
    exact ⟨u,w,z⟩

structure AddState (c : Context) (last : Bool) (l : Layout) (v : Input) (p : Address) (s : CPU) : Prop
    extends Active c (addition last) l v p s where
  first : s.reg 10 = left (l.scratch v) last
  second : s.reg 11 = right (l.scratch v) last
  dest : s.reg 12 = output (l.scratch v) last

theorem Here.addState (h : Here c (addition last) l v p s) :
    AddState c last l v p (entered c (addition last) s) :=
  ⟨h.active (by cases last <;> intro e <;> cases e),h.addArgs.1,h.addArgs.2.1,h.addArgs.2.2⟩

theorem output_region (r : Region) (last : Bool) :
    (⟨output r last,144⟩ : Region) = outputSlot r last := by
  cases last
  · simp only [output,if_false,outputSlot,Bool.false_eq_true,Assembly.addr r 728 144]
    rfl
  · simp only [output,if_true,outputSlot,Assembly.addr r 440 144]
    rfl

def addFrame (s : CPU) := Crypto.HMACSHA256.stackRegion (s.reg 2) 1504

theorem AddState.frame {z : CPU} (h : AddState c last l v (stack z).body s)
    (room : Table.Room l v (stack z)) : Within (addFrame s) (stack z).full := by
  have ptr : s.reg 2 = (stack z).child :=
    h.bank.sp.trans (by simp [Stack.child,stack])
  rw [addFrame,ptr]
  exact Stack.child_in room.space.room (by change 1504 ≤ 3776;decide)

structure AddResult (c : Context) (last : Bool) (l : Layout) (v : Input) (p : Address) (s u : CPU) : Prop where
  pc : u.pc = link c (addition last)
  bank : Bank l p u
  packet : u.reg 26 = Assembly.pairs (l.scratch v)
  value : pointValue u.mem (output (l.scratch v) last) =
    BlsG1Add.reference (readPoint s.mem (left (l.scratch v) last))
      (readPoint s.mem (right (l.scratch v) last))
  frame : ∀ q, ¬(addFrame s).Contains q → ¬(outputSlot (l.scratch v) last).Contains q →
    u.mem.cells q = s.mem.cells q

#print axioms Here.addArgs
#print axioms Here.addState
#print axioms output_region
#print axioms AddState.frame
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
