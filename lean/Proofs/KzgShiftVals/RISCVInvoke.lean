import Proofs.KzgShiftVals.RISCVTransfer

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (execute loaded CodeGrants)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrMul.RISCV64 (program SerialResult Footprints resultRegion leftRegion rightRegion stackRegion)
open Crypto.Kzg.ShiftVals.ARM64 (MemoryChange)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

open Crypto.Poly1305.RISCV64 (observations)

def Site.events (site : Site) (s : CPU) : List (List Access) :=
  observations site.code s ++ observations program (site.called s)

def Site.result (site : Site) (s : CPU) : CPU := execute program (site.called s)

structure Site.Effect (site : Site) (base : Addr) (scratch : Region) (s t : CPU) (a b : Fr) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (site.offset + 4)
  registers : ∀ r ∈ ([2#5, 9#5, 18#5, 19#5, 20#5] : List Reg), t.reg r = s.reg r
  value : (readLimbs t.mem (site.destination s)).value = encodeValue (a * b)
  memory : MemoryChange s.mem t.mem
    (fun p => scratch.Contains p ∨ (⟨site.destination s, 32⟩ : Region).Contains p)

set_option maxRecDepth 16000 in
theorem Site.execute_call (site : Site) {base : Addr} (c : Invocation base) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.start) (sp : s.reg 2#5 = (localPower c.cpu).base)
    (images : ∀ i : Image, loaded i.bytes (i.address base) s)
    (rights : ∀ i : Image, CodeGrants i.bytes (i.address base) s)
    (memory : MemoryChange c.cpu.mem s.mem (scope base c.cpu c.n).exclusive)
    (left : ReadWindow s ⟨site.destination s, 32⟩) (right : ReadWindow s ⟨site.operand s, 32⟩)
    (out : WriteWindow s ⟨site.destination s, 32⟩)
    (safeL : (childArea c.cpu).Disjoint ⟨site.destination s, 32⟩)
    (safeR : (childArea c.cpu).Disjoint ⟨site.operand s, 32⟩)
    (a b : Fr) (valueL : (readLimbs s.mem (site.destination s)).value = encodeValue a)
    (valueR : (readLimbs s.mem (site.operand s)).value = encodeValue b) :
    Path base s (site.events s) (site.result s) ∧ site.Effect base (childArea c.cpu) s (site.result s) a b := by
  let call := site.called s
  have prep := site.transfer pc (images .shift) (rights .shift)
  obtain ⟨dest, l, r, mem, keep⟩ := site.arguments pc
  have rsp : call.reg 2#5 = (localPower c.cpu).base := (keep 2 (by decide)).trans sp
  have callPC := site.destination_pc pc
  have initial : MemoryChange c.cpu.mem call.mem (scope base c.cpu c.n).exclusive := mem.symm ▸ memory
  have child := child_at c call rsp
  have leftArea : leftRegion call = ⟨site.destination s, 32⟩ := congrArg (fun p => (⟨p, 32⟩ : Region)) l
  have rightArea : rightRegion call = ⟨site.operand s, 32⟩ := congrArg (fun p => (⟨p, 32⟩ : Region)) r
  have outArea : resultRegion call = ⟨site.destination s, 32⟩ := congrArg (fun p => (⟨p, 32⟩ : Region)) dest
  have aHeld : (readLimbs call.mem (leftRegion call).base).value = encodeValue a := by
    rw [leftArea, mem]; exact valueL
  have bHeld : (readLimbs call.mem (rightRegion call).base).value = encodeValue b := by
    rw [rightArea, mem]; exact valueR
  have accessibleL : ReadWindow call (leftRegion call) := by
    rw [leftArea]
    exact ⟨left.valid, left.alignment, fun p h => mem.symm ▸ left.allowed p h⟩
  have accessibleR : ReadWindow call (rightRegion call) := by
    rw [rightArea]
    exact ⟨right.valid, right.alignment, fun p h => mem.symm ▸ right.allowed p h⟩
  have accessibleOut : WriteWindow call (resultRegion call) := by
    rw [outArea]
    exact ⟨out.valid, out.alignment, fun p h => mem.symm ▸ out.allowed p h⟩
  have disjL : (stackRegion call).Disjoint (leftRegion call) := by rw [child, leftArea]; exact safeL
  have disjR : (stackRegion call).Disjoint (rightRegion call) := by rw [child, rightArea]; exact safeR
  have disjOut : (stackRegion call).Disjoint (resultRegion call) := by rw [child, outArea]; exact safeL
  have range : (readLimbs call.mem (rightRegion call).base).value < Crypto.Kzg.FrSub.modulus := by
    rw [bHeld]
    exact Crypto.Kzg.FrInverse.encoded_canonical b
  obtain ⟨footprint, inputs, data⟩ :=
    child_operands c call callPC rsp initial accessibleL accessibleR accessibleOut disjL disjR disjOut range
  obtain ⟨calleeRights, calleeImage⟩ := prep.keeps_code (rights .product) (images .product)
  obtain ⟨answer, replay, result⟩ := product_replay call callPC calleeImage calleeRights data inputs
  have value := product_result footprint result a b aHeld bHeld
  rw [outArea] at value
  have frame := product_frame footprint result
  rw [child, outArea, mem] at frame
  refine ⟨prep.append replay,
    ⟨site.return_pc pc (c.codeAlign .shift) result, ?_, value, frame⟩⟩
  intro reg belongs
  have allowed : reg = 2#5 ∨ reg = 9#5 ∨ reg = 18#5 ∨ reg = 19#5 ∨ reg = 20#5 := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using belongs
  exact (child_keeps_loop footprint result reg allowed).trans (keep reg belongs)

end Crypto.Kzg.ShiftVals.RISCV64
