import Proofs.KzgRootsOfUnity.Qualified.RISCVLoopControl
import Proofs.KzgFrMul.RISCVFrame
import Proofs.KzgFrInverse.Scalar

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.Poly1305.RISCV64 (CodeGrants execute observations fragment_replay)
open Crypto.Kzg.FrMul.RISCV64
  (Footprints Inputs CallGrants stackRegion leftRegion rightRegion resultRegion program image_checked
   call_grants serial_effect restore_saved)
open Crypto.Baseline
open Crypto.Kzg.FrMul (referenceValue)
open Crypto.Kzg.FrMul.RISCV64 (SerialResult savedMemory load_limbs_outside save_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Kzg.FrInverse (encodeValue encode_mul)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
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

def productOutput (s : CPU) := execute program s

structure ProductData (base : Addr) (s : CPU) : Prop where
  pc : s.pc = multiplyBase base
  code : LinkedCodeLoaded base s.mem
  executable : CodeGrants Routine.multiply.bytes (Routine.multiply.address base) s
  regions : Footprints s
  inputs : Inputs s
  grants : CallGrants s
  linkAligned : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5

structure ProductResult (base : Addr) (s out : CPU) (a b : Fr) : Prop where
  path : LinkedReplay base s (Crypto.Poly1305.RISCV64.observations program s) out
  pc : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ r ∈ ([9#5, 18#5, 19#5] : List Reg), out.reg r = s.reg r
  value : (readLimbs out.mem (resultRegion s).base).value = encodeValue (a * b)
  frame : ∀ p, ¬(stackRegion s).Contains p → ¬(resultRegion s).Contains p → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem ProductData.execute {base : Addr} {s : CPU} (d : ProductData base s) (a b : Fr)
    (left : (readLimbs s.mem (leftRegion s).base).value = encodeValue a)
    (right : (readLimbs s.mem (rightRegion s).base).value = encodeValue b) :
    ProductResult base s (productOutput s) a b := by
  have start : s.pc = multiplyBase base + BitVec.ofNat 64 0 := by simpa using d.pc
  have bytes : Crypto.Poly1305.RISCV64.loaded Crypto.Kzg.FrMul.riscvInstructions (multiplyBase base) s :=
    d.code.bytes .multiply
  have grants : CodeGrants Crypto.Kzg.FrMul.riscvInstructions (multiplyBase base) s := d.executable
  obtain ⟨seen, replay⟩ := Crypto.Poly1305.RISCV64.fragment_replay
    (bytes := Crypto.Kzg.FrMul.riscvInstructions) (ops := program)
    Crypto.Kzg.FrMul.RISCV64.image_checked start bytes grants (call_grants s d.grants)
  have exactPath := of_product d.code replay
  rw [replay.observations_eq] at exactPath
  obtain ⟨words, result⟩ := serial_effect s d.inputs
  refine ⟨exactPath, result.pc.trans d.linkAligned, result.stack, ?_,
    product_value d.regions result a b left right, multiply_preserves_cells d.regions result⟩
  intro r kept
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kept
  have slots9 : (9#5, 1) ∈ Crypto.Kzg.FrMul.RISCV64.saveRegs.zipIdx := by decide +kernel
  have slots18 : (18#5, 2) ∈ Crypto.Kzg.FrMul.RISCV64.saveRegs.zipIdx := by decide +kernel
  have slots19 : (19#5, 3) ∈ Crypto.Kzg.FrMul.RISCV64.saveRegs.zipIdx := by decide +kernel
  rcases kept with rfl | rfl | rfl
  · exact restore_saved s (productOutput s) words d.regions result (9#5, 1) slots9 (by decide)
  · exact restore_saved s (productOutput s) words d.regions result (18#5, 2) slots18 (by decide)
  · exact restore_saved s (productOutput s) words d.regions result (19#5, 3) slots19 (by decide)

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
