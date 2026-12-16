import Proofs.KzgQuotientInDomain.Reset
import Proofs.KzgQuotientInDomain.ARMResetTrace

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {es : List (InstructionObservation)}

structure ResetRun (c : Context) (s t : State) (es : List (InstructionObservation)) : Prop where
  path : c.Path s es t
  after : AtIndex c t 0 (startPC .diff)
  clear : Reset c.req c.frame (view s) (view t)

theorem reset_run (h : Running c s) (p : s.pc = link c.base .batch) :
    ResetRun c s (reset s) (clearEvents s) := by
  have path := reset_path h p
  have r := h.regs
  have l := h.active.ready.layout
  have state : reset s = cleared s := clear_effect s h.write_dest
  have mem : view (reset s) = writeWords (view s) c.req.result (fun _ => 0) 4 := by
    rw [state]
    exact congrArg (fun q => writeWords (view s) q (fun _ => 0) 4) r.dest
  have stored := Reset.make l (Preserved.same mem)
    (fun q _ => congrArg (fun m : Arm64.Memory => m.cells q) mem)
  have saved : Registers c.entry (reset s) := by
    rw [state]
    exact ⟨r.stack,r.dest,r.point,r.poly,r.value,r.roots,r.factors,r.inverse⟩
  refine ⟨path,⟨⟨h.active.step path stored.stable,saved,by rw [state];exact h.live,h.mulCode⟩,?_,?_⟩,stored⟩
  · rw [state]
    change s.pc + 16#64 = _
    rw [p,link,BitVec.add_assoc];rfl
  · rw [state]
    rfl

theorem reset_pair (h : Running c s) (g : Running d t) (same : Public c d)
    (a : s.pc = link c.base .batch) (b : t.pc = link d.base .batch) :
    ∃ u v es, ResetRun c s u es ∧ ResetRun d t v es ∧ es.length ≤ 6 := by
  obtain ⟨e,n⟩ := reset_trace h g same (by rw [a,b,same.base])
  exact ⟨_,_,_,reset_run h a,by rw [e];exact reset_run g b,n⟩

end Crypto.Kzg.QuotientInDomain.ARM64
