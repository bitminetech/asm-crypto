import Proofs.KzgProofImpl.RISCVEdges

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

structure Pushed (c : Context) (k : Edge) (s u : CPU) : Prop where
  start : Running c s
  path : c.Path s (Edge.events k s) u
  store : Outside c.frame.callee (view s) (view u)
  pc : u.pc = Edge.receiver c.base k
  stack : u.reg 2#5 = c.frame.low
  ret : u.reg 1#5 = Edge.link c.base k
  same : ∀ i : BitVec 5, i ≠ 1#5 → u.reg i = s.reg i

variable {c : Context} {s u : CPU} {k : Edge}

theorem Running.push (h : Running c s) (p : s.pc = c.base + BitVec.ofNat 64 (Edge.site k)) :
    Pushed c k s (Edge.entered k s) := by
  obtain ⟨pc,ret,m,regs⟩ := Edge.transfer c.base k s p
  refine ⟨h,Edge.path k h.active.ready p,?_,pc,(regs 2#5 (by decide)).trans h.regs.stack,ret,regs⟩
  intro p hp
  unfold view
  rw [m]

theorem Pushed.active (h : Pushed c k s u) : Active c u := by
  have l := h.start.active.ready.layout
  exact h.start.active.step h.path (Preserved.stack h.store l.child l.callee_saved)

end Crypto.Kzg.ProofImpl.RISCV64
