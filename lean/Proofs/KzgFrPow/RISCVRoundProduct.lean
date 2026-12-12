import Proofs.KzgFrPow.RISCVProductRegisters
import Proofs.KzgFrInverse.Scalar

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Kzg.FrInverse (encodeValue encode_mul)
open Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (execute fragment_replay CodeGrants)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs wordAt)
open Crypto.Kzg.FrMul (referenceValue)
open Crypto.Kzg.FrMul.RISCV64
  (Inputs Footprints SerialResult CallGrants program resultRegion leftRegion rightRegion stackRegion
   savedMemory load_limbs_outside image_checked call_grants save_outside)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open EthLib.Cryptography.Bls (Fr)

private theorem output_words {s t : CPU} {answer : Words} (size : (resultRegion s).Valid)
    (effect : SerialResult s t answer) : readLimbs t.mem (resultRegion s).base = answer := by
  have word (i : Fin 4) :
      t.mem.read64 ((resultRegion s).base + BitVec.ofNat 64 (8 * i.val)) = wordAt answer i.val := by
    rw [effect.memory, writeLimbs]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := word 0
  have b := word 1
  have d := word 2
  have e := word 3
  cases answer
  simp [readLimbs, wordAt] at a b d e ⊢
  exact ⟨a, b, d, e⟩

theorem product_value {s out : CPU} {answer : Words} (areas : Footprints s)
    (result : SerialResult s out answer) (a b : Fr)
    (left : (readLimbs s.mem (leftRegion s).base).value = encodeValue a)
    (right : (readLimbs s.mem (rightRegion s).base).value = encodeValue b) :
    (readLimbs out.mem (resultRegion s).base).value = encodeValue (a * b) := by
  have originalL := load_limbs_outside s areas.stack (leftRegion s) areas.left areas.leftSeparate
    (by change 32 ≤ 32; decide)
  have originalR := load_limbs_outside s areas.stack (rightRegion s) areas.right areas.rightSeparate
    (by change 32 ≤ 32; decide)
  have numerical := result.refer
  change answer.value = referenceValue (readLimbs (savedMemory s) (leftRegion s).base).value
    (readLimbs (savedMemory s) (rightRegion s).base).value at numerical
  rw [originalL, originalR, left, right, encode_mul] at numerical
  rw [output_words areas.result result, numerical]

theorem multiply_preserves_cells {s out : CPU} {answer : Words} (areas : Footprints s)
    (effect : SerialResult s out answer) (p : Addr)
    (scratch : ¬(stackRegion s).Contains p) (dest : ¬(resultRegion s).Contains p) :
    out.mem.cells p = s.mem.cells p := by
  have bypass := caller_outside_delta (resultRegion s) areas.result p dest
  have offset : 8 * 4 ≤ (p - (resultRegion s).base).toNat := bypass
  rw [effect.memory, writeLimbs]
  exact (writeWords_outside _ _ _ 4 p offset).trans (save_outside s areas.stack p scratch)


def accumulator (s : CPU) : Addr := s.reg 2#5
def copyAddress (s : CPU) : Addr := s.reg 2#5 + 32#64
def copyArea (s : CPU) : Region := ⟨copyAddress s, 32⟩

structure RoundProductReady (site : ProductSite) (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset
  code : LinkedCodeLoaded base s.mem
  powerExec : CodeGrants Routine.power.bytes (Routine.power.address base) s
  productExec : CodeGrants Routine.multiply.bytes (Routine.multiply.address base) (site.entered s)
  data : CallGrants (site.entered s)
  areas : Footprints (site.entered s)
  inputs : Inputs (site.entered s)
  returnAligned : (base + BitVec.ofNat 64 site.returnOffset) &&& ~~~(1 : Addr) =
    base + BitVec.ofNat 64 site.returnOffset

structure RoundProductResult (site : ProductSite) (base : Addr) (s t : CPU) (a b : Fr) : Prop where
  path : LinkedReplay base s (site.events s) t
  registers : ProductRegisters site base s t
  output : (readLimbs t.mem (t.reg 2#5 + site.outputOffset)).value = encodeValue (a * b)
  code : LinkedCodeLoaded base t.mem
  frame : ∀ p, ¬(stackRegion (site.entered s)).Contains p → ¬(resultRegion (site.entered s)).Contains p →
    t.mem.cells p = s.mem.cells p

theorem RoundProductReady.retire {site : ProductSite} {base : Addr} {s : CPU}
    (ready : RoundProductReady site base s) (a b : Fr)
    (value : (readLimbs s.mem (s.reg 2#5 + site.leftOffset)).value = encodeValue a)
    (operand : (readLimbs s.mem (s.reg 2#5 + site.rightOffset)).value = encodeValue b) :
    RoundProductResult site base s (site.result s) a b := by
  have path := site.linked_product_trace ready.pc ready.code ready.powerExec ready.productExec ready.data
  obtain ⟨answer, result, _, _, _⟩ := site.run ready.pc ready.returnAligned ready.inputs
  have regs := site.retired_registers ready.pc ready.returnAligned ready.areas result

  obtain ⟨argL, argR, dest, _, _, memory, _⟩ := site.entry s base ready.pc
  have numeric := product_value ready.areas result a b
    (by rw [show (leftRegion (site.entered s)).base = _ from argL, memory]; exact value)
    (by rw [show (rightRegion (site.entered s)).base = _ from argR, memory]; exact operand)
  refine ⟨path, regs, ?_, path.keeps_code ready.code, ?_⟩
  · rw [show (resultRegion (site.entered s)).base = _ from dest] at numeric
    rw [regs.stack]
    exact numeric
  · intro p away outside
    exact (multiply_preserves_cells ready.areas result p away outside).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) memory)

end Crypto.Kzg.FrPow.RISCV64
