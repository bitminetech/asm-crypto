import Proofs.KzgFrPow.X86RoundProduct

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.Kzg.FrMul.X86_64 (pushed_byte scratchRegion resultRegion leftRegion rightRegion stackRegion savedBase)
open EthLib.Cryptography.Bls (Fr)

def callLink (s : Cpu) : Region := ⟨s.regs.get .rsp - 8#64, 8⟩

theorem ProductSite.callee_memory (site : ProductSite) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (running : s.ms = none) (target : canonical (productBase base) = true) :
    (site.callee s).mem = s.mem.writeSize .q (callLink s).base (site.return base) := by
  have next := site.callee_effect s pc running target
  have mem := (site.preparation_effect s running).2.2.2.2.1
  rw [next]
  change (site.prepare s).mem.writeSize .q _ _ = _
  rw [mem]
  rfl

theorem RoundProductReady.input_read {site : ProductSite} {base : Val} {authority : Authority} {s : Cpu}
    (ready : RoundProductReady site base authority s) (target : Region) (valid : target.Valid)
    (returnSlot : (callLink s).Valid) (apart : (callLink s).Disjoint target) (off : Nat) (fits : off + 8 ≤ target.bytes) :
    (site.callee s).mem.readSize .q (target.base + BitVec.ofNat 64 off) =
      s.mem.readSize .q (target.base + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64, site.callee_memory ready.pc ready.alive ready.target, byteView_write64]
  apply read64_eq_of_cells
  intro i
  apply write64_cells_outside
  apply caller_outside_delta (callLink s) returnSlot
  intro inCall
  refine apart _ ⟨inCall, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset target valid _ (by have := i.isLt; omega)

theorem RoundProductReady.input_limbs {site : ProductSite} {base : Val} {authority : Authority} {s : Cpu}
    (ready : RoundProductReady site base authority s) (target : Region) (valid : target.Valid)
    (returnSlot : (callLink s).Valid) (apart : (callLink s).Disjoint target) (fits : 32 ≤ target.bytes) :
    readLimbs (site.callee s).mem target.base = readLimbs s.mem target.base := by
  have word (off : Nat) (bound : off + 8 ≤ 32) :=
    ready.input_read target valid returnSlot apart off (bound.trans fits)
  have low := word 0 (by decide)
  change (site.callee s).mem.readSize .q (target.base + 0#64) = _ at low
  rw [BitVec.add_zero] at low
  simp only [readLimbs, ← byteView_read64, low, word 8 (by decide), word 16 (by decide), word 24 (by decide)]

theorem RoundProductReady.output_value {site : ProductSite} {base : Val} {authority : Authority} {s : Cpu}
    (ready : RoundProductReady site base authority s)
    (returnSlot : (callLink s).Valid)
    (leftSeparate : (callLink s).Disjoint (leftRegion (site.callee s)))
    (rightSeparate : (callLink s).Disjoint (rightRegion (site.callee s)))
    (a b : Fr) (left : (readLimbs s.mem (s.regs.get .rsp + BitVec.ofNat 64 site.left)).value = encodeValue a)
    (right : (readLimbs s.mem (s.regs.get .rsp + BitVec.ofNat 64 site.right)).value = encodeValue b) :
    (readLimbs (site.result s).mem ((site.result s).regs.get .rsp + BitVec.ofNat 64 site.output)).value = encodeValue (a * b) := by
  have entered := site.enter ready.pc ready.alive ready.target
  obtain ⟨native, regs⟩ := ready.retire_registers
  have leftArea : (leftRegion (site.callee s)).base = s.regs.get .rsp + BitVec.ofNat 64 site.left := entered.left
  have rightArea : (rightRegion (site.callee s)).base = s.regs.get .rsp + BitVec.ofNat 64 site.right := entered.right
  have dest : (resultRegion (site.callee s)).base = (site.result s).regs.get .rsp + BitVec.ofNat 64 site.output :=
    entered.destination.trans (congrArg (· + BitVec.ofNat 64 site.output) regs.stack.symm)
  have valL := ready.input_limbs _ ready.productAreas.left returnSlot leftSeparate (by change 32 ≤ 32; decide)
  have valR := ready.input_limbs _ ready.productAreas.right returnSlot rightSeparate (by change 32 ≤ 32; decide)
  have out := product_value ready.productAreas native a b
    (by rw [valL, leftArea]; exact left)
    (by rw [valR, rightArea]; exact right)
  rwa [dest] at out

end Crypto.Kzg.FrPow.X86_64
