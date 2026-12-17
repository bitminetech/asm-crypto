import Proofs.KzgProofImpl.X86Edges

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

structure Pushed (c : Context) (k : Edge) (s u : Cpu) : Prop where
  start : Running c s
  path : c.Path s (Edge.events c.adx k s) u
  store : Outside c.frame.callee (view s) (view u)
  pc : u.rip = Edge.receiver c.adx c.base k
  stack : u.regs.get .rsp = c.frame.low - 8#64
  ret : u.mem.readSize .q (u.regs.get .rsp) = Edge.link c.base k
  live : u.ms = none
  same : ∀ i, i ≠ .rsp → u.regs.get i = s.regs.get i

variable {c : Context} {s u : Cpu} {k : Edge}

theorem Running.push (h : Running c s) (p : s.rip = c.base + BitVec.ofNat 64 (Edge.site k))
    (target : canonical (Edge.receiver c.adx c.base k) = true) :
    Pushed c k s (Edge.entered c.adx c.base k s) := by
  obtain ⟨pc,sp,m,alive,regs⟩ := Edge.transfer c.adx c.base k s
  refine ⟨h,Edge.path k h.active.ready p h.live h.regs.stack target,?_,pc,?_,?_,alive.trans h.live,regs⟩
  · have g := h.active.ready.layout.good.link (by change 8 ≤ 1488;decide)
    intro p hp
    unfold view
    rw [m,h.regs.stack,Crypto.X86_64.byteView_write64]
    exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
      (Crypto.ARM64.Imported.caller_outside_delta _ g.valid p (fun hit => hp (g.inside p hit)))
  · rw [sp]
    exact congrArg (· - 8#64) h.regs.stack
  · rw [m,sp,Crypto.X86_64.read64_write64]

theorem Pushed.active (h : Pushed c k s u) : Active c u := by
  have l := h.start.active.ready.layout
  exact h.start.active.step h.path (Preserved.stack h.store l.child l.callee_saved)

end Crypto.Kzg.ProofImpl.X86_64
