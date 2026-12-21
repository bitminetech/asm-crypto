import Proofs.KzgRecoverCellsAndKzgProofs.RISCVPrepare

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks

open Crypto.Baseline (Region Authority)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64.Calls
open Crypto.Kzg.BatchImages.IndexCheck.RISCV64 (site dispatch target resume)
open Crypto.Kzg.BatchImages
open Crypto.KzgCellIndices.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (loaded CodeGrants)
open Crypto.AES128CTR.RISCV64 (runDecoded)

def child (v : Input) (s t : CPU) :=
  entered (site (.recover v)) s.pc t

variable {v : Input} {l : Layout} {s t : CPU}

theorem Prepared.instruction (p : Prepared l v s t) :
    runDecoded [call (site (.recover v))] t = child v s t :=
  call_effect (site (.recover v)) t (base := s.pc) p.pc

private theorem fields (c : CellRoutine.Call) (b : BitVec 64) (t : CPU) :
    let u := entered c b t
    u.pc = CellRoutine.target c b ∧ u.mem = t.mem ∧ u.reg 1 = CellRoutine.link 4 c b ∧
    u.reg 2 = t.reg 2 ∧ u.reg 10 = t.reg 10 ∧ u.reg 11 = t.reg 11 := by
  simp (config := {decide := true}) [entered,CPU.reg,CPU.put]

private theorem checker_of_fields (p : Prepared l v s t) (h : Entry l v s) (u : CPU)
    (pc : u.pc = target (.recover v) s.pc) (same : u.mem = t.mem)
    (link : u.reg 1 = resume (.recover v) s.pc) (sp : u.reg 2 = t.reg 2)
    (ptr : u.reg 10 = t.reg 10) (len : u.reg 11 = t.reg 11)
    (valid : (⟨target (.recover v) s.pc,32⟩ : Region).Valid)
    (align : (stack s).body.toNat % 16 = 0)
    (code : loaded instructions (target (.recover v) s.pc) t)
    (fetch : CodeGrants instructions (target (.recover v) s.pc) t)
    (even : (resume (.recover v) s.pc).toNat % 2 = 0)
    (read : ∀ a, l.indices.area.Contains a → t.mem.canRead a 1 = true) :
    IndexCheck.RISCV64.Entry l.indices (.recover v) s.pc (stack s).body u := by
  refine ⟨p.accepted,?_,pc,valid,ptr.trans p.arg,sp.trans p.sp,align,link,?_,?_,even,
    len.trans p.length,?_⟩
  · rw [same,p.mem]
    exact h.contents.data.indicesStored
  · unfold loaded
    rw [same]
    exact code
  · refine ⟨fetch.align,?_⟩
    rw [same]
    exact fetch.executable
  · rw [same]
    exact read

theorem Prepared.checker (p : Prepared l v s t) (h : Entry l v s)
    (valid : (⟨target (.recover v) s.pc,32⟩ : Region).Valid)
    (align : (stack s).body.toNat % 16 = 0)
    (code : loaded instructions (target (.recover v) s.pc) t)
    (fetch : CodeGrants instructions (target (.recover v) s.pc) t)
    (even : (resume (.recover v) s.pc).toNat % 2 = 0)
    (read : ∀ a, l.indices.area.Contains a → t.mem.canRead a 1 = true) :
    IndexCheck.RISCV64.Entry l.indices (.recover v) s.pc (stack s).body (child v s t) := by
  obtain ⟨_,dest,linkEq⟩ := dispatch (.recover v) s.pc
  obtain ⟨pc,mem,link,sp,arg,len⟩ := fields (site (.recover v)) s.pc t
  exact checker_of_fields p h _ (pc.trans dest) mem (link.trans linkEq) sp arg len
    valid align code fetch even read

#print axioms Prepared.instruction
#print axioms Prepared.checker
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
