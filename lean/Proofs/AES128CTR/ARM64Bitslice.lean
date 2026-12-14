import Proofs.AES128CTR.ARM64BitsliceIO
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)

attribute [local irreducible] byteTransposeCode bitTransposeCode bitsliceInputCode bitsliceOutputCode

def beforeBitTranspose : Arm64.Instr := .cbz .W64 false .x1 0xc4#64
def afterBitTranspose : Arm64.Instr := .cbz .W64 true .x1 0xc4#64

set_option maxRecDepth 4096 in
theorem bitslice_branches_bound :
    bitsliceInstructions[0x20 / 4]?.bind Crypto.Keccak256.ARM64.decodeChunk = some beforeBitTranspose ∧
    bitsliceInstructions[0x264 / 4]?.bind Crypto.Keccak256.ARM64.decodeChunk = some afterBitTranspose := by
  decide +kernel

private def bitslicePhases (bitPhase bytePhase : Arm64.State → Arm64.State) (s : Arm64.State) : Arm64.State :=
  let branch := runDecoded [beforeBitTranspose] s
  let beforeBits := if branch.pc = s.pc + 4#64 then bytePhase branch else branch
  let bits := bitPhase beforeBits
  let checked := runDecoded [afterBitTranspose] bits
  if checked.pc = bits.pc + 4#64 then bytePhase checked else checked

def bitsliceBody (s : Arm64.State) : Arm64.State :=
  bitslicePhases (runDecoded bitTransposeCode) (runDecoded byteTransposeCode) s

attribute [local irreducible] bitsliceBody

theorem before_bit_transpose_step (s : Arm64.State) :
    runDecoded [beforeBitTranspose] s =
      s.setPC (if s.readReg64 .x1 = 0#64 then s.pc + 0xc4#64 else s.pc + 4#64) := by
  by_cases zero : s.readReg64 .x1 = 0#64 <;>
    simp [beforeBitTranspose, runDecoded, Arm64.execInstWithSvc, Arm64.State.readReg, zero,
      Arm64.State.advancePC, Arm64.State.setPC]

theorem after_bit_transpose_step (s : Arm64.State) :
    runDecoded [afterBitTranspose] s =
      s.setPC (if s.readReg64 .x1 = 0#64 then s.pc + 4#64 else s.pc + 0xc4#64) := by
  by_cases zero : s.readReg64 .x1 = 0#64 <;>
    simp [afterBitTranspose, runDecoded, Arm64.execInstWithSvc, Arm64.State.readReg, zero,
      Arm64.State.advancePC, Arm64.State.setPC]

theorem bitslice_branch_targets_distinct (pc : BitVec 64) : pc + 0xc4#64 ≠ pc + 4#64 :=
  fun equal => (by decide : 0xc4#64 ≠ 4#64) ((BitVec.add_right_inj pc).mp equal)

private theorem pcReg (s : Arm64.State) (pc : BitVec 64) (r : BitVec 5) :
    (s.setPC pc).readReg64 (.gpr r) = s.readReg64 (.gpr r) := rfl

private theorem PCMasks (s : Arm64.State) (pc : BitVec 64) (masks : TransposeMasks s) :
    TransposeMasks (s.setPC pc) := ⟨masks.distance7, masks.distance14, masks.distance28⟩

theorem bitslice_body_phases (s : Arm64.State) :
    bitsliceBody s =
      let branch := runDecoded [beforeBitTranspose] s
      let beforeBits := if branch.pc = s.pc + 4#64 then runDecoded byteTransposeCode branch else branch
      let bits := runDecoded bitTransposeCode beforeBits
      let checked := runDecoded [afterBitTranspose] bits
      if checked.pc = bits.pc + 4#64 then runDecoded byteTransposeCode checked else checked := by
  unfold bitsliceBody bitslicePhases
  rfl

private theorem bitslice_phases_effect (bitPhase bytePhase : Arm64.State → Arm64.State)
    (bitEffect : ∀ c, TransposeMasks c →
      wordState (bitPhase c) = (fun i => transposeBits (wordState c i)) ∧
        (∀ r, outsideWords r → (bitPhase c).readReg64 (.gpr r) = c.readReg64 (.gpr r)) ∧
        (bitPhase c).mem = c.mem ∧ (bitPhase c).status = c.status ∧ (bitPhase c).sp = c.sp ∧
        (bitPhase c).pc = c.pc + 384#64)
    (byteEffect : ∀ c, wordState (bytePhase c) = transposeBytes (wordState c) ∧
      (bytePhase c).mem = c.mem ∧ (bytePhase c).status = c.status ∧ (bytePhase c).sp = c.sp ∧
      (bytePhase c).pc = c.pc + 192#64)
    (byteRegisters : ∀ c r, outsideWords r → (bytePhase c).readReg64 (.gpr r) = c.readReg64 (.gpr r))
    (s : Arm64.State) (masks : TransposeMasks s) :
    let out := bitslicePhases bitPhase bytePhase s
    wordState out = (if s.readReg64 .x1 = 0#64 then bitslice (wordState s) else unbitslice (wordState s)) ∧
      (∀ r, outsideWords r → out.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 0x308#64 := by
  dsimp only
  by_cases direction : s.readReg64 .x1 = 0#64
  · let first := s.setPC (s.pc + 0xc4#64)
    let bits := bitPhase first
    obtain ⟨words, regs, mem, live, sp, pc⟩ := bitEffect first (PCMasks s _ masks)
    have savedMode := (regs 1 (by unfold outsideWords; decide)).trans (pcReg s _ 1)
    have sameMode : bits.readReg64 .x1 = 0#64 := savedMode.trans direction
    have firstBranch : runDecoded [beforeBitTranspose] s = first := by rw [before_bit_transpose_step, if_pos direction]
    have lastBranch : runDecoded [afterBitTranspose] bits = bits.setPC (bits.pc + 4#64) := by
      rw [after_bit_transpose_step, if_pos sameMode]
    let afterBranch := bits.setPC (bits.pc + 4#64)
    obtain ⟨result, keptMem, keptLive, keptSP, endPC⟩ := byteEffect afterBranch
    have skipped : first.pc ≠ s.pc + 4#64 := bitslice_branch_targets_distinct s.pc
    have body : bitslicePhases bitPhase bytePhase s = bytePhase afterBranch := by
      simp only [bitslicePhases, firstBranch, skipped, if_false]
      rw [lastBranch]
      change (if bits.pc + 4#64 = bits.pc + 4#64 then bytePhase afterBranch else afterBranch) = _
      rw [if_pos rfl]
    rw [body, if_pos direction]
    refine ⟨?_, ?_, keptMem.trans mem, keptLive.trans live, keptSP.trans sp, ?_⟩
    · change wordState (bytePhase afterBranch) = _
      rw [result]
      change transposeBytes (wordState bits) = _
      rw [words]
      rfl
    · intro r extern
      exact (byteRegisters afterBranch r extern).trans ((regs r extern).trans (pcReg s _ r))
    · change (bytePhase afterBranch).pc = _
      rw [endPC]
      change bits.pc + 4#64 + 192#64 = _
      rw [pc]
      change s.pc + 0xc4#64 + 384#64 + 4#64 + 192#64 = _
      simp [BitVec.add_assoc]
  · let first := s.setPC (s.pc + 4#64)
    let bytes := bytePhase first
    let bits := bitPhase bytes
    obtain ⟨byteValue, byteMem, byteLive, byteSP, bytePC⟩ := byteEffect first
    have byteRegs (r : BitVec 5) (ext : outsideWords r) := (byteRegisters first r ext).trans (pcReg s _ r)
    have beforeMasks : TransposeMasks bytes :=
      ⟨(byteRegs 11 (by unfold outsideWords; decide)).trans masks.distance7,
        (byteRegs 12 (by unfold outsideWords; decide)).trans masks.distance14,
        (byteRegs 13 (by unfold outsideWords; decide)).trans masks.distance28⟩
    obtain ⟨words, regs, mem, live, sp, pc⟩ := bitEffect bytes beforeMasks
    have keptMode : bits.readReg64 .x1 = s.readReg64 .x1 :=
      (regs 1 (by unfold outsideWords; decide)).trans (byteRegs 1 (by unfold outsideWords; decide))
    have sameMode : bits.readReg64 .x1 ≠ 0#64 := by
      exact fun eq => direction (keptMode.symm.trans eq)
    have firstBranch : runDecoded [beforeBitTranspose] s = first := by rw [before_bit_transpose_step, if_neg direction]
    have lastBranch : runDecoded [afterBitTranspose] bits = bits.setPC (bits.pc + 0xc4#64) := by
      rw [after_bit_transpose_step, if_neg sameMode]
    have body : bitslicePhases bitPhase bytePhase s = bits.setPC (bits.pc + 0xc4#64) := by
      have fallthrough : first.pc = s.pc + 4#64 := rfl
      simp only [bitslicePhases, firstBranch, fallthrough, eq_self, if_true]
      rw [lastBranch]
      change (if bits.pc + 0xc4#64 = bits.pc + 4#64 then _ else _) = _
      rw [if_neg (bitslice_branch_targets_distinct bits.pc)]
    rw [body, if_neg direction]
    refine ⟨?_, fun r ext => (regs r ext).trans (byteRegs r ext), mem.trans byteMem,
      live.trans byteLive, sp.trans byteSP, ?_⟩
    · change wordState bits = _
      rw [words, byteValue]
      rfl
    · change bits.pc + 0xc4#64 = _
      rw [pc, bytePC]
      change s.pc + 4#64 + 192#64 + 384#64 + 0xc4#64 = _
      simp [BitVec.add_assoc]

theorem bitslice_body_effect (s : Arm64.State) (masks : TransposeMasks s) :
    let out := bitsliceBody s
    wordState out = (if s.readReg64 .x1 = 0#64 then bitslice (wordState s) else unbitslice (wordState s)) ∧
      (∀ r, outsideWords r → out.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 0x308#64 := by
  unfold bitsliceBody
  exact bitslice_phases_effect _ _ bit_transpose_effect byte_transpose_effect byte_transpose_registers s masks

def executeBitslice (s : Arm64.State) : Arm64.State :=
  runDecoded bitsliceOutputCode (bitsliceBody (runDecoded bitsliceInputCode s))

set_option maxRecDepth 4096 in
theorem bitslice_effect (s : Arm64.State) (reads : BitsliceReads s)
    (writes : ∀ i : Fin 8, s.mem.canWrite (bitsliceBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let input : Words := fun i => s.mem.read64 (bitsliceBuffer s + BitVec.ofNat 64 (8 * i.val))
    let words := if s.mem.read64 (s.readReg64 .x1) = 0#64 then bitslice input else unbitslice input
    let out := executeBitslice s
    out.mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (bitsliceBuffer s)
       (fun i => words (Fin.ofNat 8 i)) 8 ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status := by
  let loaded := runDecoded bitsliceInputCode s
  obtain ⟨input, masks, buffer, dir, link, memLoaded, liveLoaded, spLoaded, _⟩ := bitslice_load_effect s reads
  let staged := bitsliceBody loaded
  obtain ⟨fromBody, regs, memBody, liveBody, spBody, _⟩ := bitslice_body_effect loaded masks
  have pointer : bitsliceBuffer staged = bitsliceBuffer s :=
    (regs 0 (by unfold outsideWords; decide)).trans buffer
  have returnAddr : staged.readReg64 .lr = s.readReg64 .lr :=
    (regs 30 (by unfold outsideWords; decide)).trans link
  have mem : staged.mem = s.mem := memBody.trans memLoaded
  have canStore (i : Fin 8) : staged.mem.canWrite (bitsliceBuffer staged + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [pointer, mem]
    exact writes i
  obtain ⟨output, pc, sp, live⟩ := bitslice_store_effect staged canStore
  refine ⟨?_, pc.trans returnAddr, sp.trans (spBody.trans spLoaded), live.trans (liveBody.trans liveLoaded)⟩
  change (runDecoded bitsliceOutputCode staged).mem = _
  rw [output, pointer, mem, fromBody, input, dir]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem bitslice_register_frame (s : Arm64.State) : RegisterFrame nativeSaved s (executeBitslice s) := by
  let loaded := runDecoded bitsliceInputCode s
  have begin : RegisterFrame nativeSaved s loaded := decoded_register_frame _ bitsliceInputCode _ (by decide +kernel)
  have byteSafe (c : Arm64.State) : RegisterFrame nativeSaved c (runDecoded byteTransposeCode c) :=
    decoded_register_frame _ byteTransposeCode _ (by decide +kernel)
  have bitSafe (c : Arm64.State) : RegisterFrame nativeSaved c (runDecoded bitTransposeCode c) :=
    decoded_register_frame _ bitTransposeCode _ (by decide +kernel)
  have body (c : Arm64.State) : RegisterFrame nativeSaved c (bitsliceBody c) := by
    let branch := runDecoded [beforeBitTranspose] c
    let bytes := if branch.pc = c.pc + 4#64 then runDecoded byteTransposeCode branch else branch
    let bits := runDecoded bitTransposeCode bytes
    let checked := runDecoded [afterBitTranspose] bits
    have first : RegisterFrame nativeSaved c branch := decoded_register_frame _ [beforeBitTranspose] _ (by decide +kernel)
    have pass : RegisterFrame nativeSaved branch bytes := by
      unfold bytes
      split
      · exact byteSafe branch
      · exact RegisterFrame.refl _ _
    have second : RegisterFrame nativeSaved bits checked :=
      decoded_register_frame _ [afterBitTranspose] _ (by decide +kernel)
    have stages := ((first.trans pass).trans (bitSafe bytes)).trans second
    unfold bitsliceBody bitslicePhases
    change RegisterFrame nativeSaved c (if checked.pc = bits.pc + 4#64 then
      runDecoded byteTransposeCode checked else checked)
    split
    · exact stages.trans (byteSafe checked)
    · exact stages
  have finish : RegisterFrame nativeSaved (bitsliceBody loaded) (executeBitslice s) :=
    decoded_register_frame _ bitsliceOutputCode _ (by decide +kernel)
  exact (begin.trans (body loaded)).trans finish

end Crypto.AES128CTR.ARM64
