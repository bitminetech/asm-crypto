import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowPair

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows

open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (observations execute)

def tested (r : Rows) (s : CPU) := execute (test r) s

structure Cursor (c : Context) (r : Rows) (k n : Nat) (s : CPU) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (site r).start
  image : Installed c s
  current : (s.reg 25).toNat = k
  size : (s.reg 24).toNat = n
  rights : Grants c r .test s

variable {c : Context} {r : Rows} {s t : CPU} {k n : Nat}

theorem Cursor.position (h : Cursor c r k n s) :
    (tested r s).pc = c.base + BitVec.ofNat 64 (if k < n then bodyStart r else (site r).stop) := by
  rw [tested,branch]
  change s.pc + (if (s.reg 25).toNat < (s.reg 24).toNat then 4#64 else (site r).exitDelta) = _
  rw [h.current,h.size,h.pc]
  split
  · rw [BitVec.add_assoc]
    cases r <;> rfl
  · exact (site r).exit _

theorem Cursor.frame (_h : Cursor c r k n s) :
    Arrays.Keep s (tested r s) ∧ (tested r s).mem = s.mem ∧
    (tested r s).reg 25 = s.reg 25 := by
  rw [tested,branch]
  exact ⟨by unfold Arrays.Keep; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem Cursor.path (h : Cursor c r k n s) :
    Path c s (observations (test r) s) (tested r s) :=
  replay r .test s h.pc h.image h.rights

theorem Cursor.paired (h : Cursor c r k n s) (g : Cursor c r k n t)
    :
    ∃ log, Path c s log (tested r s) ∧ Path c t log (tested r t) ∧ log.length = 1 := by
  have pc := h.pc.trans g.pc.symm
  have eq : observations (test r) s = observations (test r) t := by
    exact (same_trace r s t pc).1
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

theorem Cursor.enter (h : Cursor c r k n s) (inside : k < n)
    (grants : Grants c r .args (tested r s)) : Body c r (tested r s) := by
  have pos := h.position
  rw [if_pos inside] at pos
  exact ⟨pos,Blocks.keep h.path h.image,
    grants⟩

#print axioms Cursor.position
#print axioms Cursor.paired
#print axioms Cursor.enter
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows
