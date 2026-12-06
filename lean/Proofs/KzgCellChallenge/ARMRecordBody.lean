import Proofs.KzgCellChallenge.ARMRecordGeometry
import Proofs.KzgCellChallenge.ARMAdvance

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (Reg State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice)

def afterIndices (s : State) : State := runDecoded cellStartCode s
def afterPayload (s : State) : State := copyBlocks (afterIndices s) 128
def afterProofLoad (s : State) : State := runDecoded loadProof (afterPayload s)
def afterProof (s : State) : State := runDecoded copyFixed48 (afterProofLoad s)
def afterRecord (s : State) : State := runDecoded (advance .cells) (afterProof s)

structure RecordReady {image : Image} {base : Word} (c : Invocation image base)
    (i : Fin c.args.entries.size) (s : State) : Prop where
  view : SharedView c s
  request : s.readReg64 .x20 = c.request.base
  index : s.readReg64 .x25 = BitVec.ofNat 64 i.val
  cursor : s.readReg64 .x24 = recordDest c i.val

structure RecordDone {image : Image} {base : Word} (c : Invocation image base)
    (i : Fin c.args.entries.size) (s : State) : Prop where
  view : SharedView c (afterRecord s)
  result : ∀ r, r ≠ Reg.x9 → r ≠ Reg.x10 → r ≠ Reg.x11 → r ≠ Reg.x12 → r ≠ Reg.x24 → r ≠ Reg.x25 →
    (afterRecord s).readReg64 r = s.readReg64 r
  pc : (afterRecord s).pc = s.pc - 8#64
  cursor : (afterRecord s).readReg64 .x24 = recordDest c (i.val + 1)
  index : (afterRecord s).readReg64 .x25 = BitVec.ofNat 64 (i.val + 1)
  stack : (afterRecord s).sp = s.sp
  live : (afterRecord s).status = s.status
  record : ByteSpan (afterRecord s).mem (recordDest c i.val) (encodeEntry c.args.entries[i])
  frame : ∀ p, ¬(recordRegion c i.val).Contains p → (afterRecord s).mem.cells p = s.mem.cells p
  indicesStatus : (afterIndices s).status = s.status
  indicesPC : (afterIndices s).pc = s.pc + 40#64
  copyGrants : CellCopyGrants (afterIndices s) 128
  copyCount : (afterIndices s).readReg64 .x12 = 128#64
  payloadStatus : (afterPayload s).status = s.status
  payloadPC : (afterPayload s).pc = s.pc + 56#64
  proofLoadStatus : (afterProofLoad s).status = s.status
  proofLoadPC : (afterProofLoad s).pc = s.pc + 68#64
  proofStatus : (afterProof s).status = s.status
  proofPC : (afterProof s).pc = s.pc + 92#64
  indicesSP : (afterIndices s).sp = s.sp
  payloadSP : (afterPayload s).sp = s.sp
  proofLoadSP : (afterProofLoad s).sp = s.sp
  payloadSource : (afterIndices s).readReg64 .x9 = cellSource c i.val
  payloadDest : (afterIndices s).readReg64 .x24 = (payloadRegion c i.val).base
  proofRequest : (afterPayload s).readReg64 .x20 = c.request.base
  proofSource : (afterProofLoad s).readReg64 .x9 = ARM64.proofSource c i.val
  proofDest : (afterProofLoad s).readReg64 .x24 = (proofRegion c i.val).base

attribute [local irreducible] copyBlocks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem complete_record {image : Image} {base : Word} {c : Invocation image base}
    {i : Fin c.args.entries.size} {s : State} (ready : RecordReady c i s) :
    RecordDone c i s := by
  let a := afterIndices s
  let b := afterPayload s
  let d := afterProofLoad s
  let e := afterProof s
  have indices := writes_indices s (cell_start_ready ready.view ready.request i ready.index ready.cursor)
  obtain ⟨aView, aSource, aDest, indexBytes, aFrame⟩ := cell_indices_written ready.view ready.request i ready.index ready.cursor
  have copyRights := cell_payload_ready aView i aSource aDest
  have blocks := cell_copy_prefix a 128 128 (by decide) (by decide) (by decide) indices.count copyRights
  obtain ⟨bView, payloadBytes, bFrame⟩ := cell_payload_written aView i aSource aDest indices.count
  have inRequest : b.readReg64 .x20 = c.request.base :=
    (blocks.other _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((indices.preserved _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.request)
  have inIndex : b.readReg64 .x25 = BitVec.ofNat 64 i.val :=
    (blocks.other _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((indices.preserved _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.index)
  have load := load_proof b (request_register_read bView inRequest 6)
  have dView : SharedView c d := by
    change SharedView c (runDecoded loadProof b)
    exact ⟨fun p => by rw [load.2.1]; exact bView.permissions p,
      fun p held => by rw [load.2.1]; exact bView.cells p held,
      fun p n allowed => by rw [load.2.1]; exact bView.readable p n allowed⟩
  have dSource : d.readReg64 .x9 = proofSource c i.val := by
    change (runDecoded loadProof b).readReg64 .x9 = _
    have address : b.mem.read64 (b.readReg64 .x20 + 48#64) = c.request.proofs :=
      request_register_word bView inRequest 6
    rw [load.1, inIndex, address, proofSource, BitVec.ofNat_mul]
    change BitVec.ofNat 64 i.val * 48#64 + c.request.proofs = c.request.proofs + 48#64 * BitVec.ofNat 64 i.val
    rw [BitVec.mul_comm, BitVec.add_comm]
  have dDest : d.readReg64 .x24 = (proofRegion c i.val).base := by
    change (runDecoded loadProof b).readReg64 .x24 = _
    rw [load.2.2.2.2.2 _ (by decide) (by decide), show b.readReg64 .x24 = a.readReg64 .x24 + BitVec.ofNat 64 (16 * 128) from blocks.dest,
      show a.readReg64 .x24 = (payloadRegion c i.val).base from aDest, payloadRegion, proofRegion, regionSlice, regionSlice, BitVec.add_assoc, ← BitVec.ofNat_add]
  have copy := copy48_effect d (proof_copy_ready dView i dSource dDest)
  obtain ⟨eView, proofBytes, eFrame⟩ := proof_copy_written dView i dSource dDest
  have advance := advance_effect .cells e
  have bPC : b.pc = s.pc + 56#64 := by
    rw [show b.pc = a.pc + (if (128 : Nat) = 128 then 16 else 0) from blocks.pc,
      show a.pc = s.pc + 40#64 from indices.pc]
    change s.pc + 40#64 + 16#64 = _
    bv_omega
  have bLive : b.status = s.status := blocks.live.trans indices.status
  have dPC : d.pc = s.pc + 68#64 := by
    rw [show d.pc = b.pc + 12#64 from load.2.2.1, bPC]
    bv_omega
  have dLive : d.status = s.status := load.2.2.2.2.1.trans bLive
  have ePC : e.pc = s.pc + 92#64 := by
    rw [show e.pc = d.pc + 24#64 from copy.1, dPC]
    bv_omega
  have eLive : e.status = s.status := copy.2.2.2.1.trans dLive
  have finalMem : (afterRecord s).mem = e.mem := advance.memory
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, advance.live.trans eLive, ?_, ?_,
    indices.status, indices.pc, copyRights, indices.count, bLive, bPC, dLive, dPC, eLive, ePC,
    indices.stack, blocks.stack.trans indices.stack, load.2.2.2.1.trans (blocks.stack.trans indices.stack),
    aSource, aDest, inRequest, dSource, dDest⟩
  · intro p
    rw [finalMem]
    exact eView.permissions p
  · intro p hp
    rw [finalMem]
    exact eView.cells p hp
  · intro p n allowed
    rw [finalMem]
    exact eView.readable p n allowed
  · intro r h9 h10 h11 h12 h24 h25
    exact (advance.preserved r h24 h25).trans ((copy.2.2.2.2 r h10 h11).trans
      ((load.2.2.2.2.2 r h9 h10).trans ((blocks.other r h24 h9 h12 h10 h11).trans
        (indices.preserved r h9 h10 h11 h12 h24))))
  · rw [show (afterRecord s).pc = e.pc + (-100#64) from advance.pc, ePC]
    bv_omega
  · rw [show (afterRecord s).readReg64 .x24 = e.readReg64 .x24 + 48#64 from advance.cursor,
      show e.readReg64 .x24 = d.readReg64 .x24 from copy.2.2.2.2 _ (by decide) (by decide),
      dDest, proofRegion, regionSlice, recordDest, BitVec.add_assoc,
      ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    apply congrArg (fun offset : Nat => c.cpu.readReg64 .x2 + BitVec.ofNat 64 offset)
    unfold recordOffset
    omega
  · rw [show (afterRecord s).readReg64 .x25 = e.readReg64 .x25 + 1#64 from advance.index,
      show e.readReg64 .x25 = d.readReg64 .x25 from copy.2.2.2.2 _ (by decide) (by decide),
      show d.readReg64 .x25 = b.readReg64 .x25 from load.2.2.2.2.2 _ (by decide) (by decide), inIndex]
    exact (BitVec.ofNat_add (n := 64) i.val 1).symm
  · exact advance.stack.trans (copy.2.2.1.trans (load.2.2.2.1.trans (blocks.stack.trans indices.stack)))
  · rw [finalMem]
    have fit := record_fits c.args i.val i.isLt
    have iSize : (eight c.args.entries[i].commitmentIndex.toNat ++ eight c.args.entries[i].cellIndex.toNat).size = 16 := by
      simp [eight, ByteArray.size]
    have pSize : (⟨(encodeCell c.args.entries[i].evaluations).toArray⟩ : ByteArray).size = 2048 := by
      simp only [ByteArray.size, Vector.size_toArray]
      decide
    have firstB := span_before c (off := recordOffset c.args i.val) (written := recordOffset c.args i.val + 16)
      (length := 2048) (by rw [iSize]) (by omega) bFrame indexBytes
    have firstD : ByteSpan d.mem _ _ := load.2.1.symm ▸ firstB
    have payloadD : ByteSpan d.mem _ _ := load.2.1.symm ▸ payloadBytes
    have firstE := span_before c (off := recordOffset c.args i.val) (written := recordOffset c.args i.val + 2064)
      (length := 48) (by rw [iSize]; omega) (by omega) eFrame firstD
    have payloadE := span_before c (off := recordOffset c.args i.val + 16) (written := recordOffset c.args i.val + 2064)
      (length := 48) (by rw [pSize]) (by omega) eFrame payloadD
    unfold encodeEntry
    apply ByteSpan.append
    · apply ByteSpan.append firstE
      rw [iSize, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact payloadE
    · rw [ByteArray.size_append, iSize, pSize]
      change ByteSpan e.mem ((c.cpu.readReg64 .x2 + BitVec.ofNat 64 (recordOffset c.args i.val)) + BitVec.ofNat 64 (16 + 2048)) _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact proofBytes
  · intro p away
    rw [finalMem]
    exact (eFrame p (fun hit => away (record_proof_inside c i p hit))).trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) load.2.1).trans
        ((bFrame p (fun hit => away (record_payload_inside c i p hit))).trans
          (aFrame p (fun hit => away (record_indices_inside c i p hit)))))

end Crypto.Kzg.CellChallenge.ARM64
