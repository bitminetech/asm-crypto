import Proofs.KzgVerifyCellKzgProofBatch.ARMRowPair

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows

open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def tested (r : Rows) (s : State) := runDecoded (test r) s

structure Cursor (c : Context) (r : Rows) (k n : Nat) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (site r).start
  image : Installed c s
  current : (s.readReg64 .x27).toNat = k
  size : (s.readReg64 .x26).toNat = n
  live : s.status = .Running

variable {c : Context} {r : Rows} {s t : State} {k n : Nat}

theorem Cursor.position (h : Cursor c r k n s) :
    (tested r s).pc = c.base + BitVec.ofNat 64 (if k < n then bodyStart r else (site r).stop) := by
  rw [tested,branch]
  change s.pc + (if (s.readReg64 .x27).toNat < (s.readReg64 .x26).toNat then 8#64 else (site r).exitDelta) = _
  rw [h.current,h.size,h.pc]
  split
  · rw [BitVec.add_assoc]
    cases r <;> rfl
  · exact (site r).exit _

theorem Cursor.frame (_h : Cursor c r k n s) :
    Arrays.Keep s (tested r s) ∧ (tested r s).mem = s.mem ∧
    (tested r s).readReg64 .x27 = s.readReg64 .x27 := by
  rw [tested,branch]
  exact ⟨by unfold Arrays.Keep; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem Cursor.path (h : Cursor c r k n s) :
    Path c s (decodedEvents (test r) s) (tested r s) :=
  replay r .test s h.pc h.image (h.frame.1.2.2.2.2.2.2.2.2.2.trans h.live)

theorem Cursor.paired (h : Cursor c r k n s) (g : Cursor c r k n t)
    (sp : s.sp = t.sp) :
    ∃ log, Path c s log (tested r s) ∧ Path c t log (tested r t) ∧ log.length = 2 := by
  have pc := h.pc.trans g.pc.symm
  have eq : decodedEvents (test r) s = decodedEvents (test r) t := by
    have i := BitVec.eq_of_toNat_eq (h.current.trans g.current.symm)
    have size := BitVec.eq_of_toNat_eq (h.size.trans g.size.symm)
    exact (same_trace r s t pc sp i size).1
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

theorem Cursor.enter (h : Cursor c r k n s) (inside : k < n)
    (read : Readable r (tested r s)) : Body c r (tested r s) := by
  have pos := h.position
  rw [if_pos inside] at pos
  exact ⟨pos,Blocks.keep h.path h.image,
    h.frame.1.2.2.2.2.2.2.2.2.2.trans h.live,read⟩

#print axioms Cursor.position
#print axioms Cursor.paired
#print axioms Cursor.enter
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows
