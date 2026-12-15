import Proofs.BlsSkToPk.RISCVMulCaller

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.BlsG1Mul.Standard.RISCV64 (ImageGrants images_public entryLiteral EntryLiteral
  EntryChildCode activeStack doubleAnchor addAnchor double_placement add_placement savedArea)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 18000
set_option maxHeartbeats 4600000



open Crypto.BlsG1Mul.Standard.RISCV64 (EntryOutput addBase)
open Crypto.BlsG1Add.Standard.RISCV64 (extent poolRegion oneRegion)
open Crypto.BlsG1Double (pointRegion)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.RISCV64 (Access)

open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsSkToPk.Image (riscvInstructions)
open Crypto.BlsG1Mul.Standard.RISCV64 (EntryResources)


open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.BlsG1Mul.Standard.RISCV64 (ambient_entry_return_pair traceCount entryStack)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

structure Multiplied (s x : CPU) : Prop where
  pc : x.pc = s.pc+122#64
  stack : x.reg 2#5 = (layoutAt s).low
  output : x.reg 18#5 = s.reg 11#5
  value : pointValue x.mem ((layoutAt s).low+176#64) = coordinates (product (key s))
  frame : ∀ p, ¬(layoutAt s).callee.Contains p → ¬(layoutAt s).result.Contains p →
    x.mem.cells p = (mulEntry s).mem.cells p

variable {s t x y : CPU}

theorem multiplied (h : AtMul s (mulEntry s)) (ret : ReturnFacts (mulEntry s) x)
    (res : pointValue x.mem ((mulEntry s).reg 12#5) =
      coordinates (Crypto.BlsG1Mul.reference (readLimbs (mulEntry s).mem ((mulEntry s).reg 11#5)).value generator))
    (frame : ∀ p, ¬(entryStack (mulEntry s)).Contains p → ¬(pointRegion ((mulEntry s).reg 12#5)).Contains p →
      x.mem.cells p = (mulEntry s).mem.cells p) : Multiplied s x := by
  have reg : pointRegion ((mulEntry s).reg 12#5) = (layoutAt s).result := by
    rw [pointRegion,h.result];exact (layoutAt s).result_eq.symm
  rw [reg,h.stack_eq] at frame
  rw [h.result,h.scalar] at res
  have scalar : (readLimbs (mulEntry s).mem (layoutAt s).low).value =
      Crypto.BlsSecretKey.keyValue (key s) := h.memory.scalar
  rw [scalar] at res
  exact ⟨ret.pc.trans h.link,ret.sp.trans h.stack,(ret.saved 3).trans h.output,res,frame⟩

theorem multiply_pair (hs : AtMul s (mulEntry s)) (ht : AtMul t (mulEntry t))
    (a : EntryResources (mulEntry s)) (b : EntryResources (mulEntry t))
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    ∃ x y, ∃ (e : List (List Access)), e.length = traceCount ∧
      Replay (imagesAt s) (mulEntry s) e x ∧ Replay (imagesAt t) (mulEntry t) e y ∧
      Multiplied s x ∧ Multiplied t y := by
  have low : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,sp]
  have eq : (mulEntry s).pc = (mulEntry t).pc := by rw [hs.pc,ht.pc,pc]
  obtain ⟨x,y,e,p,q,_,_,u,v,_,_,fx,fy,_,_,gx,gy,len⟩ :=
    ambient_entry_return_pair (mulEntry s) (mulEntry t) (p := generator) (q := generator) a b
      (by rw [hs.point];exact hs.memory.point) (by rw [ht.point];exact ht.memory.point)
      (.inr generator_curve) (.inr generator_curve) eq (by rw [hs.stack,ht.stack,low])
      (by rw [hs.result,ht.result,low]) (by rw [hs.scalar,ht.scalar,low]) (by rw [hs.point,ht.point,low])
  exact ⟨x,y,e,len,embed_multiply hs.pc p,embed_multiply (eq.trans ht.pc) q,
    multiplied hs u fx gx,multiplied ht v fy gy⟩

end Crypto.BlsSkToPk.RISCV64
