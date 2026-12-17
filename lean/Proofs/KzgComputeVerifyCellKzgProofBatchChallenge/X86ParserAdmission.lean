import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Validator
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.BlobToPoly.X86_64

def countLiteral (base : Address) : Region := ⟨base + BitVec.ofInt 64 x86CountDelta,8⟩

variable {s v u : Cpu} {b : Buffers} {q : Request} {fixed : Region → Prop} {base : Address}
variable {auth : Authority}

theorem Launch.parser (h : Launch s v u .parse base) (a : EntryData s b q fixed)
    (work : Working v b q q.m) (i : Fin q.cells.size)
    (input : v.regs.get .rdi = (b.cells.item 2048 i.val).base)
    (count : v.regs.get .rsi = (countLiteral base).base)
    (output : v.regs.get .rdx = b.values.base)
    (image : ComputeCellsImage (CallSite.parse.target base) auth u)
    (literal : (byteView u.mem).read64 (countLiteral base).base = 64#64)
    (aligned : (countLiteral base).base.toNat % 8 = 0)
    (rights : AccessRights b (stack s) fixed auth)
    (ret : canonical (CallSite.parse.link base) = true)
    (immutable : ∀ r ∈ fixedRegions (CallSite.parse.target base) u, fixed r ∨ r = linkArea u) :
    ParseEntry b q i (stack s) fixed (CallSite.parse.target base) auth u := by
  have raw := ((h.stable a work.ready).transport work.ready work.payload).1
  have area : countArea u = countLiteral base := by
    rw [countArea,h.second,count]
    rfl
  refine ⟨work.ready,raw,h.pc,image,?_,by rw [area];exact aligned,
    h.first.trans input,h.third.trans output,Nat.le_trans (by decide) h.frame.room,h.frame.align,
    ?_,h.frame.inside 200 (by decide),
    h.live.trans work.live,immutable,h.frame.held,h.frame.link,h.frame.below 200 (by decide),
    rights.read,rights.write⟩
  · rw [countWord,area,byteView_read64]
    exact literal
  · rw [h.link]
    exact ret

#print axioms Launch.parser
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
