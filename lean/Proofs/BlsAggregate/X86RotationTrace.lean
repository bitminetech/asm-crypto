import Proofs.BlsAggregate.X86Round

set_option maxRecDepth 21000
set_option maxHeartbeats 3200000
namespace Crypto.BlsAggregate.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

theorem parent_trace_append (xs ys : List Instr) (s : Cpu) :
    parentTrace (xs ++ ys) s = parentTrace xs s ++ parentTrace ys (execute xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,parentTrace,ih]
    rfl

theorem iterate_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    parentTrace iterate s = parentTrace iterate t ∧ (parentTrace iterate s).length = 3 := by
  have a := (advance_effect s ls).2.2.2.2.2.2.2.1
  have b := (advance_effect t lt).2.2.2.2.2.2.2.1
  rw [iterate_bytes,parent_trace_append,parent_trace_append]
  simp only [parentTrace,a,b]
  simp only [advance,parentTrace]
  rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ ls rfl,
    Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ lt rfl]
  simp only [Cpu.setFlags,Cpu.setReg,Cpu.setRip,pc]
  exact ⟨rfl,rfl⟩

def rotationTrace (s : Cpu) := parentTrace exchange s ++ parentTrace iterate (execute exchange s)

theorem rotation_public (s t : Cpu) (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none)
    : rotationTrace s = rotationTrace t ∧ (rotationTrace s).length = 4 := by
  obtain ⟨_,_,_,_,_,_,_,a,ps⟩ := exchange_effect s ls
  obtain ⟨_,_,_,_,_,_,_,b,pt⟩ := exchange_effect t lt
  obtain ⟨eq,len⟩ := iterate_public (execute exchange s) (execute exchange t) a b (by rw [ps,pt,pc])
  unfold rotationTrace
  refine ⟨?_,?_⟩
  · rw [eq,exchange_events,exchange_events,pc]
  · rw [List.length_append,len,exchange_events];rfl

#print axioms parent_trace_append
#print axioms iterate_public
#print axioms rotation_public

end Crypto.BlsAggregate.X86_64
