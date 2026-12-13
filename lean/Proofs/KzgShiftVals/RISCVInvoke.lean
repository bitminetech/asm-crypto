import Proofs.KzgShiftVals.RISCVTransfer
import Proofs.KzgShiftVals.RISCVCopy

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

def Site.child (site : Site) (s : CPU) : CPU := execute program (site.called s)

def Site.events (site : Site) (s : CPU) : List (List Access) :=
  observations site.code s ++ (observations program (site.called s) ++ site.copyEvents (site.child s))

def Site.result (site : Site) (s : CPU) : CPU := site.written (site.child s)

structure Site.Effect (site : Site) (base : Addr) (scratch temporary : Region) (s t : CPU) (a b : Fr) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (site.copyOffset + 18)
  registers : ∀ r ∈ ([2#5, 9#5, 18#5, 19#5, 20#5] : List Reg), t.reg r = s.reg r
  childPC : (site.child s).pc = base + BitVec.ofNat 64 (site.offset + 4)
  childRegisters : ∀ r ∈ ([2#5, 9#5, 18#5, 19#5, 20#5] : List Reg), (site.child s).reg r = s.reg r
  childOutput : (resultRegion (site.called s)).Disjoint (leftRegion (site.called s)) ∧
    (resultRegion (site.called s)).Disjoint (rightRegion (site.called s))
  value : (readLimbs t.mem (site.destination s)).value = encodeValue (a * b)
  memory : MemoryChange s.mem t.mem
    (fun p => (scratch.Contains p ∨ temporary.Contains p) ∨ (⟨site.destination s, 32⟩ : Region).Contains p)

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
    (copyAway : (temporaryArea c.cpu).Disjoint ⟨site.destination s, 32⟩)
    (rightAway : (temporaryArea c.cpu).Disjoint ⟨site.operand s, 32⟩)
    (a b : Fr) (valueL : (readLimbs s.mem (site.destination s)).value = encodeValue a)
    (valueR : (readLimbs s.mem (site.operand s)).value = encodeValue b) :
    Path base s (site.events s) (site.result s) ∧ site.Effect base (childArea c.cpu) (temporaryArea c.cpu) s (site.result s) a b := by
  let call := site.called s
  have prep := site.transfer pc (images .shift) (rights .shift)
  obtain ⟨dest, l, r, mem, keep⟩ := site.arguments pc
  have rsp : call.reg 2#5 = (localPower c.cpu).base := (keep 2 (by decide)).trans sp
  have callPC := site.destination_pc pc
  have initial : MemoryChange c.cpu.mem call.mem (scope base c.cpu c.n).exclusive := mem.symm ▸ memory
  have child := child_at c call rsp
  have leftArea : leftRegion call = ⟨site.destination s, 32⟩ := congrArg (fun p => (⟨p, 32⟩ : Region)) l
  have rightArea : rightRegion call = ⟨site.operand s, 32⟩ := congrArg (fun p => (⟨p, 32⟩ : Region)) r
  have outArea : resultRegion call = temporaryArea c.cpu :=
    congrArg (fun p => (⟨p, 32⟩ : Region)) (dest.trans ((congrArg (· + 32#64) sp).trans (temporary_address c.cpu)))
  have outputLeft : (resultRegion call).Disjoint (leftRegion call) := by
    rw [outArea, leftArea]
    exact copyAway
  have outputRight : (resultRegion call).Disjoint (rightRegion call) := by
    rw [outArea, rightArea]
    exact rightAway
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
    exact (temporary_windows c initial).2
  have disjL : (stackRegion call).Disjoint (leftRegion call) := by rw [child, leftArea]; exact safeL
  have disjR : (stackRegion call).Disjoint (rightRegion call) := by rw [child, rightArea]; exact safeR
  have disjOut : (stackRegion call).Disjoint (resultRegion call) := by rw [child, outArea]; exact child_temporary_apart c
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
  have registers (reg : Reg) (belongs : reg ∈ ([2#5, 9#5, 18#5, 19#5, 20#5] : List Reg)) :
      (site.child s).reg reg = s.reg reg := by
    have allowed : reg = 2#5 ∨ reg = 9#5 ∨ reg = 18#5 ∨ reg = 19#5 ∨ reg = 20#5 := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using belongs
    exact (child_keeps_loop footprint result reg allowed).trans (keep reg belongs)
  have returned := site.return_pc pc (c.codeAlign .shift) result
  obtain ⟨shiftRights, shiftImage⟩ := (prep.append replay).keeps_code (rights .shift) (images .shift)
  have ambient := memory.trans (frame.weaken (fun p h => .inl (h.elim (child_member c p) (temporary_inside c p))))
  have src : (site.child s).reg 2#5 + 32#64 = (temporaryArea c.cpu).base :=
    (congrArg (· + 32#64) ((registers 2 (by decide)).trans sp)).trans (temporary_address c.cpu)
  have dst : site.copyDestination (site.child s) = site.destination s := by
    cases site
    · change ((Site.value.child s).reg 20#5 <<< 5) + (Site.value.child s).reg 9#5 = _
      rw [registers 20#5 (by decide), registers 9#5 (by decide)]
      rfl
    · exact registers 2 (by decide)
  have writable : WriteWindow (site.child s) ⟨site.destination s, 32⟩ :=
    ⟨out.valid, out.alignment, fun p h => (frame.writings p 1).trans (out.allowed p h)⟩
  obtain ⟨copyPath, copied⟩ := site.copy_product (site.child s) returned shiftImage shiftRights
    (temporaryArea c.cpu) ⟨site.destination s, 32⟩ rfl rfl src dst (temporary_windows c ambient).1 writable copyAway
  exact ⟨prep.append (replay.append copyPath),
    ⟨copied.pc, fun r h => (copied.registers r h).trans (registers r h),
      returned, registers, ⟨outputLeft, outputRight⟩, (congrArg Words.value copied.value).trans value,
      (frame.weaken (fun _ h => Or.inl h)).trans (copied.memory.weaken (fun _ h => Or.inr h))⟩⟩

end Crypto.Kzg.ShiftVals.RISCV64
