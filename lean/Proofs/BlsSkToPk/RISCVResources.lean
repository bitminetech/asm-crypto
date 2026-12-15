import Proofs.BlsSkToPk.RISCVCompressShift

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


open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.BlsFpPow.RISCV64 (Window)
open Crypto.BlsG1Compress.RISCV64 (SkData codeMember constantsMember)
open Crypto.Baseline (BorrowScope Region)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Mul.Standard.RISCV64 (codeBytes)

def region (s : CPU) (i : Part) : Region :=
  ⟨(imagesAt s).address i,byteLength ((imagesAt s).bytes i)+2⟩
def compressStatic (s : CPU) (p : Addr) :=
  codeMember (compressBase s.pc) s p ∨ constantsMember (compressBase s.pc) s p
def mulStatic (s : CPU) (p : Addr) :=
  (entryLiteral (anchor s)).Contains p ∨
  (∃ op, (BlsG1Double.Standard.RISCV64.poolRegion (dbl (anchor s)) op).Contains p) ∨
  (∃ op, (poolRegion (add (anchor s)) op).Contains p) ∨ (oneRegion (add (anchor s))).Contains p

def scopeAt (s : CPU) : BorrowScope where
  shared p := (∃ i, (region s i).Contains p) ∨ (input s).Contains p ∨ (table s).Contains p ∨
    (generatorXY s.pc).Contains p ∨ (oneLiteral s.pc).Contains p ∨ mulStatic s p ∨ compressStatic s p
  exclusive p := (layoutAt s).area.Contains p ∨ (output s).Contains p

structure Resources (s : CPU) : Prop where
  start : Prefix s
  validImages : ∀ i, (region s i).Valid
  compression : SkData (compressBase s.pc) s
  out : Window (output s)
  stackAway : ∀ p, (layoutAt s).area.Contains p → ¬(scopeAt s).shared p
  outputAway : ∀ p, (output s).Contains p → ¬((scopeAt s).shared p ∨ (layoutAt s).area.Contains p)
  readOutput : ∀ p, (output s).Contains p → s.mem.canRead p 1 = true
  writeOutput : ∀ p, (output s).Contains p → s.mem.canWrite p 1 = true
  stackRAM : RAMWindow (compressStack s).base 1600
  resultRAM : RAMWindow (layoutAt s).result.base 144
  linkAligned : (s.reg 1#5).toNat % 2 = 0
  ram : ∀ p, (scopeAt s).protected p → RAMWindow p 1

variable {s t : CPU}

theorem static_shared (s : CPU) (p : Addr) (h : compressStatic s p) : (scopeAt s).shared p :=
  .inr (.inr (.inr (.inr (.inr (.inr h)))))

theorem Resources.good (r : Resources s) : (layoutAt s).Good := r.start.parser.space

theorem AtCompress.parts (h : AtCompress s t) :
    BlsG1Compress.RISCV64.frame t = (layoutAt s).part 448 1600 ∧
    BlsG1Compress.RISCV64.input t = (layoutAt s).part 2224 144 ∧
    BlsG1Compress.RISCV64.output t = Crypto.BlsSkToPk.RISCV64.output s := by
  refine ⟨?_,?_,?_⟩
  · rw [BlsG1Compress.RISCV64.frame,h.stack];exact (compress_area s).symm
  · rw [BlsG1Compress.RISCV64.input,h.input];exact (layoutAt s).result_eq.symm
  · rw [BlsG1Compress.RISCV64.output,h.output];rfl

end Crypto.BlsSkToPk.RISCV64
