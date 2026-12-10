import Proofs.BlsFp2SignBit.RISCVStandardSecond
import Proofs.BlsFp2SignBit.RISCVStandardSelect

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

variable {base : Addr} {c : Invocation base}

def selected (s : CPU) := execute selectSign (reduced s)

structure SelectFacts (c : Invocation base) (s t : CPU) : Prop where
  pc : t.pc = base + 100#64
  sp : t.reg 2#5 = frameBase c.cpu
  word : t.mem.read64 (outputRegion c.cpu).base =
    reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
      (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes
  exterior : ∀ p, ¬(outputRegion c.cpu).Contains p → t.mem.cells p = s.mem.cells p

set_option maxRecDepth 14000 in
theorem select_facts {s : CPU} {events : List (List Access)} (path : LinkedRun base c.cpu events s)
    (ready : BeforeSelect c s) : SelectFacts c s (selected s) := by
  have reduced := reduce_effect s
  have final := emit_effect (Crypto.BlsFp2SignBit.RISCV64.StandardCall.reduced s)
  have target : (Crypto.BlsFp2SignBit.RISCV64.StandardCall.reduced s).reg 9#5 = (outputRegion c.cpu).base :=
    reduced.output.trans ready.output
  have pointer : s.reg 18#5 + 48#64 = (coefficient c.cpu true).base := by
    rw [ready.input]
    rfl
  have low : (componentOutput c.cpu false).base = frameBase c.cpu := outer_location _
  have high : (componentOutput c.cpu true).base = frameBase c.cpu + 8#64 :=
    component_output_location _ true
  have equal : (selected s).mem = s.mem.write64 (outputRegion c.cpu).base
      (reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
        (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes) := by
    rw [selected, final.memory, target, reduced.memory, reduced.aggregate, pointer,
      c.keeps_coefficient path true, reduced.stack, ready.stack, ← high, ← low, ready.low, ready.high]
    exact congrArg (s.mem.write64 (outputRegion c.cpu).base)
      (select_word _ _ c.lowCanonical c.highCanonical)
  refine ⟨?_, final.stack.trans (reduced.stack.trans ready.stack), ?_, ?_⟩
  · rw [selected, final.pc, reduced.pc, ready.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [equal]
    simpa only [writeWords, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      (writeWords_word s.mem (outputRegion c.cpu).base (fun _ =>
        reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
          (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes) 1 0 (by decide) (by decide))
  · intro p safe
    rw [equal]
    exact write64_cells_outside _ _ _ _ (caller_outside_delta _ c.outputValid p safe)

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
