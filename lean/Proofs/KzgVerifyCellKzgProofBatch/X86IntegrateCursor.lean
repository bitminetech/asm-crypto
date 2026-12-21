import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateControl

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
open Blocks (Context Installed)
open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)

open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals)

open Crypto.HMACSHA256.X86_64 (rangeEvents)

structure Cursor (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values) (es : Array CosetEvals)
    (u : Cpu) (i : Nat) (s : Cpu) : Prop where
  pc : s.rip = c.base + 1322#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  progress : Accumulator.Progress l v y es i (byteView s.mem)
  idx : (Rows.index s).toNat = i
  live : s.ms = none

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {y : Values} {es : Array CosetEvals} {p : Prefix} {i : Nat}

theorem start (d : Reset.Done c l v p u s) (source : Accumulator.Progress l v y es 0 (byteView s.mem)) :
    Cursor c l v p y es u 0 s := by
  refine ⟨d.pc,d.image,d.bank,source,?_,d.live⟩
  rw [d.first];rfl

def tested (s : Cpu) := execute (code .test) s

structure Test (c : Context) (s : Cpu) : Prop where
  target : canonical (s.rip + 223#64) = true
  rights : Grants c .test s

theorem Cursor.effect (h : Cursor c l v p y es u i s) (a : Test c s) :
    Arrays.Keep s (tested s) ∧ (tested s).mem = s.mem ∧
    (tested s).rip = c.base + (if i < v.commitments.size then 1338#64 else 1545#64) ∧
    (tested s).regs.get .rax = Rows.index s := by
  rw [tested,Control.branch _ h.live a.target,h.idx,h.bank.count,h.pc]
  split <;> simp (config := {decide := true}) [Arrays.Keep,Regs.get_set_ne,BitVec.add_assoc]

theorem Cursor.path (h : Cursor c l v p y es u i s) (a : Test c s) :
    Path c s (Native.eventsFor (code .test) s) (tested s) := by
  exact replay (c := c) .test s h.pc h.image a.rights

theorem Cursor.pair (h : Cursor c l v p y es u i s) (g : Cursor c l v p y es w i t)
    (same : stack u = stack w)
    (a : Test c s) (b : Test c t) :
    ∃ log, Path c s log (tested s) ∧ Path c t log (tested t) ∧ log.length = 3 := by
  have pc := h.pc.trans g.pc.symm
  have sp := h.bank.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans g.bank.sp.symm)
  have eq : Native.eventsFor (code .test) s = Native.eventsFor (code .test) t := by
    change rangeEvents (code .test) s = rangeEvents (code .test) t
    exact (Control.same_trace s t h.live g.live pc sp).1
  exact ⟨_,h.path a,eq.symm ▸ g.path b,rfl⟩

#print axioms start
#print axioms Cursor.effect
#print axioms Cursor.path
#print axioms Cursor.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
