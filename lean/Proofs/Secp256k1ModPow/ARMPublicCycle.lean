import Proofs.Secp256k1ModPow.ARMPublicGate

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

def copyFlow (dst src : Arm64.Reg) (outOff inOff : BitVec 12) (keep : RegisterSet) : PublicFlow :=
  [(address .x13 src inOff, 13#5 :: keep), (address .x14 dst outOff, 14#5 :: 13#5 :: keep)] ++
    fixedRegisters (14#5 :: 13#5 :: keep) ((copyWords dst src outOff inOff).drop 2)

private theorem after_square {base : Word} (s : Arm64.State) (init : Ready s)
    (pc : s.pc = base + 96#64) (live : s.status = .Running)
    (code : (imageAt base .exponentiate).CodeLoaded s.mem) (mul : (imageAt base .multiply).CodeLoaded s.mem) :
    (imageAt base .multiply).CodeLoaded (savedSquare s).mem := by
  have raw := ProductSite.square.linked pc code mul live init
  have offset : (ProductSite.square.result s).pc = base + BitVec.ofNat 64 116 := by
    rw [(ProductSite.square.preserves s init).pc, pc, BitVec.add_assoc]
    rfl
  obtain ⟨_, copy⟩ := Crypto.Poly1305.ARM64.fragment_replay copy_checked offset (raw.keeps_code code)
    ((square_effect s init).1.regs.status.trans live)
  have walk := Crypto.ARM64.Linked.replay_linked (imageAt := imageAt base) (routine := .exponentiate) copy
    (Crypto.Poly1305.ARM64.checkStraightLine_permitted copy_checked)
  exact walk.keeps_code (raw.keeps_code mul)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 2500000 in
private theorem products_public {base : Word} {s t : Arm64.State} (pub : PublicLoop s t) (i : Fin 256)
    (pc : s.pc = base + 96#64) (cl : s.readReg64 .x22 = BitVec.ofNat 64 i.val)
    (cr : t.readReg64 .x22 = BitVec.ofNat 64 i.val)
    (a : Ready s) (b : Ready t) (liveLeft : s.status = .Running) (bt : t.status = .Running)
    (codeS : (imageAt base .exponentiate).CodeLoaded s.mem) (codeT : (imageAt base .exponentiate).CodeLoaded t.mem)
    (mulS : (imageAt base .multiply).CodeLoaded s.mem) (mulT : (imageAt base .multiply).CodeLoaded t.mem) :
    productTraces s = productTraces t ∧ PublicLoop (products s) (products t) := by
  let sqS := savedSquare s
  let sqT := savedSquare t
  have se := (square_effect s a).1
  have te := (square_effect t b).1
  obtain ⟨obs, inner⟩ := ProductSite.square.trace_public pub pc liveLeft bt a b mulS mulT
  have sqLiveS := se.regs.status.trans liveLeft
  have sqLiveT := te.regs.status.trans bt
  have common : PublicRegisters [] (ProductSite.square.result s) (ProductSite.square.result t) :=
    ⟨inner.pc,inner.stack,by simp⟩
  have copied : decodedEvents saveSquare (ProductSite.square.result s) = decodedEvents saveSquare (ProductSite.square.result t) :=
    (paired_flow (copyFlow .sp .sp 32 64 []) common (fun h => by cases h) (by decide +kernel) sqLiveS sqLiveT).1
  have same := pub.transfer se.regs te.regs (by rw [se.pc, te.pc, pub.pc]) se.stable.exponent te.stable.exponent
  have sqCounterS := se.regs.counter.trans cl
  have sqCounterT := te.regs.counter.trans cr
  obtain ⟨bits, taken, after⟩ := gate_trace same i se.ready te.ready sqCounterS sqCounterT sqLiveS sqLiveT
  let gs := branch sqS
  let gt := branch sqT
  have ps := branch_effect sqS i se.ready sqCounterS
  have pt := branch_effect sqT i te.ready sqCounterT
  unfold productTraces products
  change (ProductSite.square.trace s ++ decodedEvents saveSquare (ProductSite.square.result s) ++ decodedEvents (examineBit ++ [skip]) sqS ++
    (if branchTaken sqS then ProductSite.multiply.trace gs else [])) =
    (ProductSite.square.trace t ++ decodedEvents saveSquare (ProductSite.square.result t) ++ decodedEvents (examineBit ++ [skip]) sqT ++
    (if branchTaken sqT then ProductSite.multiply.trace gt else [])) ∧
    PublicLoop (if branchTaken sqS then ProductSite.multiply.result gs else gs)
      (if branchTaken sqT then ProductSite.multiply.result gt else gt)
  rw [obs, copied, bits, ← taken]
  cases take : branchTaken sqS
  · simp only [Bool.false_eq_true, if_false]
    exact ⟨rfl, after⟩
  · simp only [if_true]
    have location : gs.pc = base + BitVec.ofNat 64 ProductSite.multiply.prepareOffset := by
      rw [ps.pc, ps.tested.symm.trans take, if_pos rfl, se.pc, pc, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have l := after_square s a pc liveLeft codeS mulS
    have r := after_square t b (pub.pc.symm.trans pc) bt codeT mulT
    have loadsS : (imageAt base .multiply).CodeLoaded gs.mem := ps.memory ▸ l
    have loadsT : (imageAt base .multiply).CodeLoaded gt.mem := pt.memory ▸ r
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

end Crypto.Secp256k1.ModPow.ARM64
