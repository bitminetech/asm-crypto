import Proofs.KzgVerifyCellKzgProofBatch.X86RowPair

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows

open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

def tested (r : Rows) (s : Cpu) := execute (test r) s

structure Cursor (c : Context) (r : Rows) (k n : Nat) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 (site r).start
  image : Installed c s
  current : (index s).toNat = k
  size : (count s).toNat = n
  live : s.ms = none
  target : canonical (s.rip + (site r).exitDelta) = true
  rights : Grants c r .test s

variable {c : Context} {r : Rows} {s t : Cpu} {k n : Nat}

theorem Cursor.position (h : Cursor c r k n s) :
    (tested r s).rip = c.base + BitVec.ofNat 64 (if k < n then bodyStart r else (site r).stop) := by
  rw [tested,branch _ _ h.live h.target]
  change s.rip + (if (index s).toNat < (count s).toNat then body r else (site r).exitDelta) = _
  rw [h.current,h.size,h.pc]
  split
  · rw [BitVec.add_assoc]
    cases r <;> rfl
  · exact (site r).exit _

theorem Cursor.frame (h : Cursor c r k n s) :
    Arrays.Keep s (tested r s) ∧ (tested r s).mem = s.mem ∧
    (tested r s).regs.get .rax = index s := by
  rw [tested,branch _ _ h.live h.target]
  simp (config := {decide := true}) [Arrays.Keep,Regs.get_set_ne]

theorem Cursor.path (h : Cursor c r k n s) :
    Path c s (Native.eventsFor (test r) s) (tested r s) :=
  replay r .test s h.pc h.image h.rights

theorem Cursor.paired (h : Cursor c r k n s) (g : Cursor c r k n t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ log, Path c s log (tested r s) ∧ Path c t log (tested r t) ∧ log.length = 3 := by
  have pc := h.pc.trans g.pc.symm
  have eq : Native.eventsFor (test r) s = Native.eventsFor (test r) t := by
    have same : ∀ u, Native.eventsFor (test r) u = rangeEvents (test r) u := by
      intro u
      cases r <;> rfl
    rw [same,same]
    exact (same_trace r s t h.live g.live pc sp).1
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

theorem Cursor.enter (h : Cursor c r k n s) (inside : k < n)
    (grants : Grants c r .args (tested r s))
    (target : canonical (BatchImages.CellRoutine.target (call r) c.base) = true)
    (push : Crypto.HMACSHA256.X86_64.PermittedAccesses c.auth (prepared r (tested r s))
      (BatchImages.CellRoutine.X86_64.Calls.call (call r))
      (BatchImages.CellRoutine.X86_64.Calls.callPush (prepared r (tested r s)))) : Body c r (tested r s) := by
  have pos := h.position
  rw [if_pos inside] at pos
  exact ⟨pos,h.path.keeps_code c.text h.image,
    h.frame.1.2.2.2.2.2.2.2.trans h.live,grants,target,push⟩

#print axioms Cursor.position
#print axioms Cursor.paired
#print axioms Cursor.enter
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
