import Proofs.KzgVerifyCellKzgProofBatch.ShiftProgress
import Proofs.KzgVerifyCellKzgProofBatch.X86ShiftArgs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
open Blocks (Context Installed)
open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)

open Table (Prefix)

open Crypto.HMACSHA256.X86_64 (rangeEvents)

structure Cursor (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u : Cpu) (i : Nat) (s : Cpu) : Prop where
  pc : s.rip = c.base + 1231#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  progress : Shifts.Progress l v y i (byteView s.mem)
  pointer : s.regs.get .r12 = Shifts.indices l v
  idx : (s.regs.get .rcx).toNat = i
  live : s.ms = none

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {y : Values} {p : Prefix} {i : Nat}

def tested (s : Cpu) := execute (code .test) s

structure Test (c : Context) (s : Cpu) : Prop where
  target : canonical (s.rip + 66#64) = true
  rights : Grants c .test s

theorem Cursor.effect (h : Cursor c l v p y u i s) (a : Test c s) :
    Arrays.Keep s (tested s) ∧ (tested s).mem = s.mem ∧
    (tested s).rip = c.base + (if i < v.commitments.size then 1238#64 else 1297#64) ∧
    (tested s).regs.get .rcx = s.regs.get .rcx := by
  rw [tested,Control.branch _ h.live a.target,h.idx,h.bank.count,h.pc]
  split <;> simp (config := {decide := true}) [Arrays.Keep,BitVec.add_assoc]

theorem Cursor.path (h : Cursor c l v p y u i s) (a : Test c s) :
    Path c s (Native.eventsFor (code .test) s) (tested s) := by
  exact replay (c := c) .test s h.pc h.image a.rights

theorem Cursor.pair (h : Cursor c l v p y u i s) (g : Cursor c l v p y w i t)
    (same : stack u = stack w)
    (a : Test c s) (b : Test c t) :
    ∃ log, Path c s log (tested s) ∧ Path c t log (tested t) ∧ log.length = 2 := by
  have pc := h.pc.trans g.pc.symm
  have sp := h.bank.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans g.bank.sp.symm)
  have eq : Native.eventsFor (code .test) s = Native.eventsFor (code .test) t := by
    exact (Control.same_trace s t h.live g.live pc sp).1
  exact ⟨_,h.path a,eq.symm ▸ g.path b,rfl⟩

#print axioms Cursor.effect
#print axioms Cursor.path
#print axioms Cursor.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
