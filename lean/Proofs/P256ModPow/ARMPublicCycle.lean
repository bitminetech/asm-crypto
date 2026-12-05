import Proofs.P256ModPow.ARMPublicGate

namespace Crypto.P256.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 2500000 in
private theorem products_public {base : Word} {s t : Arm64.State} (pub : PublicLoop s t) (i : Fin 256)
    (pc : s.pc = base + 96#64) (cl : s.readReg64 .x22 = BitVec.ofNat 64 i.val)
    (cr : t.readReg64 .x22 = BitVec.ofNat 64 i.val)
    (a : Ready s) (b : Ready t) (liveLeft : s.status = .Running) (bt : t.status = .Running)
    (codeS : (imageAt base .exponentiate).CodeLoaded s.mem) (codeT : (imageAt base .exponentiate).CodeLoaded t.mem)
    (mulS : (imageAt base .multiply).CodeLoaded s.mem) (mulT : (imageAt base .multiply).CodeLoaded t.mem) :
    productTraces s = productTraces t ∧ PublicLoop (products s) (products t) := by
  let sqS := ProductSite.square.result s
  let sqT := ProductSite.square.result t
  have se := ProductSite.square.product_effect s a
  have te := ProductSite.square.product_effect t b
  obtain ⟨obs, same⟩ := ProductSite.square.trace_public pub pc liveLeft bt a b mulS mulT
  have sqLiveS := se.regs.status.trans liveLeft
  have sqLiveT := te.regs.status.trans bt
  have sqCounterS := se.regs.counter.trans cl
  have sqCounterT := te.regs.counter.trans cr
  obtain ⟨bits, taken, after⟩ := gate_trace same i se.ready te.ready sqCounterS sqCounterT sqLiveS sqLiveT
  let gs := branch sqS
  let gt := branch sqT
  have ps := branch_effect sqS i se.ready sqCounterS
  have pt := branch_effect sqT i te.ready sqCounterT
  unfold productTraces products
  change (ProductSite.square.trace s ++ decodedEvents (examineBit ++ [skip]) sqS ++
    (if branchTaken sqS then ProductSite.multiply.trace gs else [])) =
    (ProductSite.square.trace t ++ decodedEvents (examineBit ++ [skip]) sqT ++
    (if branchTaken sqT then ProductSite.multiply.trace gt else [])) ∧
    PublicLoop (if branchTaken sqS then ProductSite.multiply.result gs else gs)
      (if branchTaken sqT then ProductSite.multiply.result gt else gt)
  rw [obs, bits, ← taken]
  cases take : branchTaken sqS
  · simp only [Bool.false_eq_true, if_false]
    exact ⟨rfl, after⟩
  · simp only [if_true]
    have location : gs.pc = base + BitVec.ofNat 64 ProductSite.multiply.prepareOffset := by
      rw [ps.pc, ps.tested.symm.trans take, if_pos rfl, se.pc, pc, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have l := ProductSite.square.linked pc codeS mulS liveLeft a
    have r := ProductSite.square.linked (pub.pc.symm.trans pc) codeT mulT bt b
    have loadsS : (imageAt base .multiply).CodeLoaded gs.mem := ps.memory ▸ l.keeps_code mulS
    have loadsT : (imageAt base .multiply).CodeLoaded gt.mem := pt.memory ▸ r.keeps_code mulT
    obtain ⟨tail, same⟩ := ProductSite.multiply.trace_public after location (ps.regs.status.trans sqLiveS)
      (pt.regs.status.trans sqLiveT) ps.ready pt.ready loadsS loadsT
    rw [tail]
    exact ⟨rfl, same⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem cycle_public {base : Word} {s t : Arm64.State} (pub : PublicLoop s t) (i : Fin 256)
    (pc : s.pc = base + 96#64) (cl : s.readReg64 .x22 = BitVec.ofNat 64 i.val)
    (cr : t.readReg64 .x22 = BitVec.ofNat 64 i.val) (a : Ready s) (b : Ready t)
    (liveLeft : s.status = .Running) (bt : t.status = .Running)
    (codeS : (imageAt base .exponentiate).CodeLoaded s.mem) (codeT : (imageAt base .exponentiate).CodeLoaded t.mem)
    (mulS : (imageAt base .multiply).CodeLoaded s.mem) (mulT : (imageAt base .multiply).CodeLoaded t.mem) :
    cycleTrace s = cycleTrace t ∧ PublicLoop (cycle s) (cycle t) := by
  obtain ⟨head, both⟩ := products_public pub i pc cl cr a b liveLeft bt codeS codeT mulS mulT
  have left := cycle_effect s i a cl
  have right := cycle_effect t i b cr
  have same : PublicRegisters [22#5] (products s) (products t) := by
    refine ⟨both.pc, both.stack, ?_⟩
    intro r h
    have eq : r = 22#5 := List.mem_singleton.mp h
    subst r
    exact both.index
  have last := (paired_flow (fixedRegisters [22#5] latch) same (fun h => by cases h)
    (by decide +kernel) (left.status.trans liveLeft) (right.status.trans bt)).1
  refine ⟨congrArg₂ List.append head last, ⟨?_, ?_, ?_, ?_, ?_, left.index.trans right.index.symm, ?_⟩⟩
  · rw [left.pc, right.pc, pub.pc]
  · rw [left.stack, right.stack, pub.stack]
  · rw [left.result, right.result, pub.output]
  · rw [left.exponent, right.exponent, pub.exponent]
  · rw [left.table, right.table, pub.table]
  · exact left.stable.exponent.trans (pub.bits.trans right.stable.exponent.symm)

end Crypto.P256.ModPow.ARM64
