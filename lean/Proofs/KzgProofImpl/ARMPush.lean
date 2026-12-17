import Proofs.KzgProofImpl.ARMEdges

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.ARM64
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

structure Pushed (c : Context) (k : Edge) (s u : State) : Prop where
  start : Running c s
  path : c.Path s (Edge.events k s) u
  store : Outside c.frame.callee (view s) (view u)
  pc : u.pc = Edge.receiver c.base k
  stack : u.sp = c.frame.low
  ret : u.readReg64 .lr = Edge.link c.base k
  live : u.status = .Running
  same : ∀ i : BitVec 5, i ≠ 30#5 → u.regs.regs i = s.regs.regs i

variable {c : Context} {s u : State} {k : Edge}

theorem Running.push (h : Running c s) (p : s.pc = c.base + BitVec.ofNat 64 (Edge.site k)) :
    Pushed c k s (Edge.entered k s) := by
  obtain ⟨pc,ret,sp,m,alive,regs⟩ := Edge.transfer c.base k s p
  refine ⟨h,Edge.path k h.active.ready p h.live,?_,pc,sp.trans h.regs.stack,ret,alive.trans h.live,regs⟩
  intro p hp
  unfold view
  rw [m]

theorem Pushed.active (h : Pushed c k s u) : Active c u := by
  have l := h.start.active.ready.layout
  exact h.start.active.step h.path (Preserved.stack h.store l.child l.callee_saved)

end Crypto.Kzg.ProofImpl.ARM64
