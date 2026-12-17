import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVValidator
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.BlobToPoly.RISCV64

def countLiteral (base : Address) : Region := ⟨base + BitVec.ofInt 64 riscvCountDelta,8⟩

variable {s v u : CPU} {b : Buffers} {q : Request} {fixed : Region → Prop} {base : Address}

theorem Launch.parser (h : Launch s v u .parse base) (a : EntryData s b q fixed)
    (work : Working v b q q.m) (i : Fin q.cells.size)
    (input : v.reg 10#5 = (b.cells.item 2048 i.val).base)
    (count : v.reg 11#5 = (countLiteral base).base)
    (output : v.reg 12#5 = b.values.base)
    (image : ComputeCellsImage (CallSite.parse.target base) u)
    (literal : u.mem.read64 (countLiteral base).base = 64#64)
    (aligned : (countLiteral base).base.toNat % 8 = 0)
    (rights : AccessRights b (stack s) fixed u)
    (ret : (CallSite.parse.link base).toNat % 2 = 0)
    (code : ∀ j, fixed (imageArea (CallSite.parse.target base) j))
    (pool : fixed (poolArea (CallSite.parse.target base)))
    (radix : fixed (radixArea (CallSite.parse.target base)))
    (word : fixed (countLiteral base)) :
    ParseEntry b q i (stack s) fixed (CallSite.parse.target base) u := by
  have raw := ((h.stable a work.ready).transport work.ready work.payload).1
  have area : countArea u = countLiteral base := by
    rw [countArea,h.second,count]
    rfl
  refine ⟨work.ready,raw,h.pc,image,?_,by rw [area];exact aligned,
    h.first.trans input,h.third.trans output,Nat.le_trans (by decide) h.frame.room,h.frame.align,
    ?_,h.frame.inside 336 (by decide),
    code,pool,radix,by rw [area];exact word,rights.read,rights.write⟩
  · rw [countWord,area]
    exact literal
  · rw [h.link]
    exact ret

#print axioms Launch.parser
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
