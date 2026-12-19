import Proofs.BlsMillerLoop.RISCVSerial
import Proofs.BlsMillerLoop.Protection
import Proofs.BlsMillerLoop.RISCVSchedule

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.Baseline
open Crypto.BlsMillerLoop.Image
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (CPU Access memoryEvent MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)

structure Call (base : Word) where
  cpu : CPU
  xs : List Pair
  sc : BorrowScope
  input : AtEntry (buffers cpu) (memory cpu) xs
  protection : Protection (buffers cpu) (stack cpu) sc
  entry : Entry cpu
  perm : ScopedPermissions sc cpu.mem
  placed : Placement cpu sc
  pc : cpu.pc = base

variable {base : Word}

structure Call.Environment (p : Call base) where
  schedule : MemorySchedule p.sc.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ i a, EnvironmentAccess p.sc (event i a)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine p.cpu

def Call.Run (p : Call base) (env : p.Environment) (e : Trace) (out : CPU) : Prop :=
  ∃ final, SailPath env.schedule 0 env.machine p.cpu e final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

def Allowed (sc : BorrowScope) (es : Trace) :=
  ∀ e ∈ es, ∀ a ∈ e, CallAccess sc (memoryEvent a)

structure Call.Result (p : Call base) (out : CPU) : Prop where
  published : Published (buffers p.cpu) (stack p.cpu) p.sc p.cpu.mem out.mem p.xs
  returned : out.pc = p.cpu.reg 1
  top : out.reg 2 = p.cpu.reg 2
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = p.cpu.reg (frameSlot i.val).register
  platform : out.reg 3 = p.cpu.reg 3 ∧ out.reg 4 = p.cpu.reg 4

noncomputable def Call.bound (p : Call base) := instructionBound (buffers p.cpu).count

def Call.Same (p q : Call base) : Prop := SamePublic p.cpu q.cpu ∧ p.xs = q.xs

theorem Call.realize (p : Call base) (env : p.Environment) {s : CPU} {e : Trace}
    (run : Path p.cpu p.cpu e s) (value : Outcome p.cpu s p.xs) :
    ∃ out, p.Run env e out ∧ p.Result out ∧ Allowed p.sc e := by
  have access := run.borrowed p.perm
  obtain ⟨final,out,walk,view,sys,agree⟩ := run.sail p.entry.placed p.placed env.schedule 0
    (.refl _ _) access env.board env.initial
  have reg (i : Crypto.RISCV64.Reg) : out.reg i = s.reg i := by
    simp only [CPU.reg,agree.registers]
  exact ⟨out,⟨final,walk,view,sys⟩,⟨p.protection.publish p.entry.access.frame
    value.holds value.frame agree.memory,agree.pc.symm.trans value.link,
    (reg _).trans value.stack,fun i => (reg _).trans (value.saved i),
    (reg _).trans value.platform.1,(reg _).trans value.platform.2⟩,access⟩

theorem Call.paired (p q : Call base) (x : p.Environment) (y : q.Environment) (same : p.Same q) :
    ∃ a b e, List.length e ≤ p.bound ∧ p.Run x e a ∧ q.Run y e b ∧
      p.Result a ∧ q.Result b ∧ Allowed p.sc e ∧ Allowed q.sc e := by
  have input := q.input
  rw [← same.2] at input
  obtain ⟨u,v,e,n,first,last,left,right⟩ := serial p.entry q.entry same.1 p.input input
  rw [same.2] at right
  obtain ⟨o,run,res,access⟩ := p.realize x first left
  obtain ⟨t,path,ok,held⟩ := q.realize y last right
  exact ⟨o,t,e,n,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired

end Crypto.BlsMillerLoop.RISCV64
