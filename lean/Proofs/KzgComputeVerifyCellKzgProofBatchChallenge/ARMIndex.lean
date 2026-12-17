import Proofs.KzgExtendedCells.ARMPad
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMLoop
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMCallSetup

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported

theorem index_effect (s : State) (b : Buffers) (q : Request) (i : Fin q.n)
    (v : b.Valid q) (p : b.Payload q s.mem)
    (ptr : s.readReg64 .x20 = b.commitmentIndices.data)
    (cursor : s.readReg64 .x28 = BitVec.ofNat 64 i.val)
    (count : s.readReg64 .x26 = BitVec.ofNat 64 q.m)
    (read : s.mem.canRead (b.commitmentIndices.item 8 i.val).base 8 = true) :
    let u := runDecoded (readIndex ++ indexBad) s
    u.pc = s.pc + (if q.commitmentIndices[i.val].toNat < q.m then 12#64 else 312#64) ∧
    u.mem = s.mem ∧ u.status = s.status ∧ u.sp = s.sp ∧
    Crypto.Kzg.ExtendedCells.ARM64.FixedCPU s u ∧
    ∀ r : BitVec 5, r ≠ 9#5 → u.regs.regs r = s.regs.regs r := by
  let t := ((s.writeReg64 .x9 (s.mem.read64 (b.commitmentIndices.item 8 i.val).base))).advancePC
  have load : runDecoded (readIndex.take 1) s = t := by
    rw [readIndex_bytes]
    have address : b.commitmentIndices.data + (BitVec.ofNat 64 i.val <<< 3) =
        (b.commitmentIndices.item 8 i.val).base := b.commitmentIndices.shifted _ 3
    simp (config := {decide := true}) [State.readReg64,RegFile.read] at ptr cursor
    simp (config := {decide := true}) [t,readIndexOps,runDecoded,execInstWithSvc,execLdr,evalAddrMode,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,
      State.writeReg,State.readReg64,State.writeReg64,extendVal,RegFile.read,ptr,cursor,address,read]
  have eq : runDecoded (readIndex ++ indexBad) s =
      runDecoded ((readIndex.drop 1) ++ indexBad) t := by
    rw [← load,← Crypto.Poly1305.ARM64.run_append,← List.append_assoc,List.take_append_drop]
  rw [eq,indexBad_effect]
  have range := p.in_range v i
  unfold Request.indexOK at range
  have get : t.readReg64 .x26 = BitVec.ofNat 64 q.m := count
  have val : t.readReg64 .x9 = s.mem.read64 (b.commitmentIndices.item 8 i.val).base := rfl
  simp only [boundState,get,val,range]
  refine ⟨?_,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,?_⟩
  · change s.pc + 4#64 + _ = _
    split <;> simp only [BitVec.add_assoc] <;> rfl
  · intro r ne
    simp [t,State.setPC,State.setPState,State.advancePC,State.writeReg64,RegFile.write,ne]

#print axioms index_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
