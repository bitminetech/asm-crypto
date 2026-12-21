import Proofs.KzgRecoverCellsAndKzgProofs.X86WordIter

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.WordLoop
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open FactorCall (Keep)
open Transfer (Fits Copied)
open Crypto.X86_64 (byteView)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)

def trace (b : Site) (s : Cpu) := eventsFor (code b) s
def after (c : Context) (b : Site) := c.base + (BitVec.ofNat 64 (offset b) + bytes b)

structure At (b : Site) (c : Context) (p q : Address) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 (offset b)
  image : Installed c s
  input : src b s = p
  dest : dst b s = q
  live : s.ms = none
  access : Grants c b s

structure Result (b : Site) (c : Context) (p q : Address) (s : Cpu) (xs : Log) (t : Cpu) : Prop where
  path : Path c s xs t
  keep : Keep s t
  pc : t.rip = after c b
  index : b = .stride → t.regs.get .rcx = s.regs.get .rcx
  data : Copied p q 32 (byteView s.mem) (byteView t.mem)
  length : xs.length = 8

variable {b : Site} {c : Context} {p q : Address} {s t : Cpu}
attribute [local irreducible] copied

theorem At.move (h : At b c p q s) (fit : Fits p q 32) :
    Result b c p q s (trace b s) (copied b s) := by
  obtain ⟨keep,pc,index,mem⟩ := copy_effect b s h.live
  have data : (byteView (copied b s).mem) =
      Crypto.Kzg.VerifyCellKzgProofBatch.Totals.copied (byteView s.mem) p q := by
    rw [mem,h.input,h.dest]
    exact Crypto.BlsG1Neg.X86_64.copied_words_memory 4 s.mem p q fit.srcValid fit.dstValid fit.separate
  refine ⟨?_,keep,?_,fun _ => index,?_,?_⟩
  · unfold copied trace
    rw [log]
    exact replay b _ h.pc h.image h.access
  · rw [pc,h.pc,BitVec.add_assoc];rfl
  · rw [data]
    exact Short.copiedBytes fit _
  · cases b <;> rfl

theorem At.paired (h : At b c p q s) (g : At b c p q t) (fit : Fits p q 32) :
    ∃ xs m n, Result b c p q s xs m ∧ Result b c p q t xs n := by
  have eq : trace b s = trace b t := copy_trace b s t h.live g.live (h.pc.trans g.pc.symm)
    (h.input.trans g.input.symm) (h.dest.trans g.dest.symm)
  exact ⟨_,_,_,h.move fit,eq.symm ▸ g.move fit⟩

#print axioms At.move
#print axioms At.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.WordLoop
