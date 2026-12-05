import Proofs.KzgFrInverse.RISCVProductRegisters
import Proofs.KzgFrInverse.RISCVControlPath

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.FrMul.RISCV64 (CallGrants Footprints Inputs SerialResult program stackRegion resultRegion)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def accumulator (s : CPU) : Addr := s.reg 2#5
def copyAddress (s : CPU) : Addr := s.reg 2#5 + 32#64
def copyArea (s : CPU) : Region := ⟨copyAddress s, 32⟩

structure RoundProductReady (site : ProductSite) (base : Addr) (s : CPU) : Prop where
  pc : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset
  code : LinkedCodeLoaded base s.mem
  powerExec : CodeGrants Routine.power.bytes (Routine.power.address base) s
  productExec : CodeGrants Routine.multiply.bytes (Routine.multiply.address base) (site.entered s)
  data : CallGrants (site.entered s)
  areas : Footprints (site.entered s)
  inputs : Inputs (site.entered s)
  returnAligned : (powerBase base + BitVec.ofNat 64 site.returnOffset) &&& ~~~(1 : Addr) =
    powerBase base + BitVec.ofNat 64 site.returnOffset

structure RoundProductResult (site : ProductSite) (base : Addr) (s t : CPU) (a b : Fr) : Prop where
  path : LinkedReplay base s (site.events s) t
  registers : ProductRegisters site base s t
  output : (readLimbs t.mem (accumulator t)).value = encodeValue (a * b)
  code : LinkedCodeLoaded base t.mem
  frame : ∀ p, ¬(stackRegion (site.entered s)).Contains p → ¬(resultRegion (site.entered s)).Contains p →
    t.mem.cells p = s.mem.cells p

theorem RoundProductReady.retire {site : ProductSite} {base : Addr} {s : CPU}
    (ready : RoundProductReady site base s) (a b : Fr)
    (value : (readLimbs s.mem (accumulator s)).value = encodeValue a)
    (operand : (readLimbs s.mem (s.reg 2#5 + site.rightOffset)).value = encodeValue b) :
    RoundProductResult site base s (site.result s) a b := by
  have path := site.linked_product_trace ready.pc ready.code ready.powerExec ready.productExec ready.data
  obtain ⟨answer, result, _, _, _⟩ := site.run ready.pc ready.returnAligned ready.inputs
  have regs := site.retired_registers ready.pc ready.returnAligned ready.areas result
  have numeric := site.output_value ready.pc ready.areas result a b value operand
  have stack : accumulator (site.result s) = s.reg 2#5 := regs.stack
  refine ⟨path, regs, ?_, path.keeps_code ready.code, ?_⟩
  · rw [stack]
    exact numeric
  · intro p away outside
    exact (multiply_preserves_cells ready.areas result p away outside).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) (site.entered_memory s))

theorem RoundProductResult.keeps_block {site : ProductSite} {base : Addr} {s t : CPU} {a b : Fr}
    (ran : RoundProductResult site base s t a b) (area : Region) (valid : area.Valid)
    (stackAway : (stackRegion (site.entered s)).Disjoint area)
    (accAway : (resultRegion (site.entered s)).Disjoint area)
    (off : Nat) (fit : off + 8 ≤ area.bytes) :
    t.mem.read64 (area.base + BitVec.ofNat 64 off) = s.mem.read64 (area.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have seen : area.Contains (area.base + BitVec.ofNat 64 (off + i.val)) :=
    caller_region_contains_offset area valid _ (by have := i.isLt; omega)
  exact ran.frame _ (fun p => stackAway _ ⟨p, seen⟩) (fun p => accAway _ ⟨p, seen⟩)

end Crypto.Kzg.FrInverse.RISCV64
