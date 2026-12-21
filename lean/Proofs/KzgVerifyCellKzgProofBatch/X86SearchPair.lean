import Proofs.KzgVerifyCellKzgProofBatch.X86SearchTrace
import Proofs.KzgVerifyCellKzgProofBatch.X86ArrayStrides

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search.Block

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

open Blocks (Context Installed)
open Crypto.Kzg.BatchImages.X86_64 (record)

structure At (c : Context) (p : Part) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 (offset p)
  image : Installed c s
  live : s.ms = none
  grants : Grants c p s

variable {c : Context} {p : Part} {s t : Cpu}

def events (p : Part) (s : Cpu) := record s.rip (ops p) (accesses s p)

theorem At.path (h : At c p s) : Path c s (events p s) (out p s) := by
  have g := replay p s h.pc h.image h.grants
  rw [trace p s h.live] at g
  exact g

def Same (s t : Cpu) : Part → Prop
  | .fetch | .insert => slot s = slot t
  | .publish => destination s = destination t
  | _ => True

theorem At.paired (h : At c p s) (g : At c p t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (same : Same s t p) :
    ∃ log, Path c s log (out p s) ∧ Path c t log (out p t) ∧ log.length = (ops p).length := by
  have pc := h.pc.trans g.pc.symm
  have eq : events p s = events p t := by
    cases p <;> simp only [Same] at same <;>
      simp only [events,accesses,addr,pc,sp,same]
  exact ⟨_,h.path,eq.symm ▸ g.path,by cases p <;> rfl⟩

#print axioms At.path
#print axioms At.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search.Block
