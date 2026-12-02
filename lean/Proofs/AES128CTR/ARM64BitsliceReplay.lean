import Proofs.AES128CTR.ARM64BitsliceBound
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)

def bitsliceFirstEvents (s : Arm64.State) := decodedEvents [beforeBitTranspose] s
def bitsliceLastEvents (s : Arm64.State) := decodedEvents [afterBitTranspose] s

def bitsliceBodyEvents (s : Arm64.State) : List InstructionObservation :=
  if s.readReg64 .x1 = 0#64 then
    let first := s.setPC (s.pc + 0xc4#64)
    let bits := runDecoded bitTransposeCode first
    let selected := bits.setPC (bits.pc + 4#64)
    (bitsliceFirstEvents s ++ decodedEvents bitTransposeCode first) ++
      (bitsliceLastEvents bits ++ decodedEvents byteTransposeCode selected)
  else
    let first := s.setPC (s.pc + 4#64)
    let bytes := runDecoded byteTransposeCode first
    let bits := runDecoded bitTransposeCode bytes
    ((bitsliceFirstEvents s ++ decodedEvents byteTransposeCode first) ++ decodedEvents bitTransposeCode bytes) ++
      bitsliceLastEvents bits

def bitsliceEvents (s : Arm64.State) : List InstructionObservation :=
  let input := runDecoded bitsliceInputCode s
  (decodedEvents bitsliceInputCode s ++ bitsliceBodyEvents input) ++
    decodedEvents bitsliceOutputCode (bitsliceBody input)

private theorem bitslice_body_event_count (s : Arm64.State) : (bitsliceBodyEvents s).length = 146 := by
  unfold bitsliceBodyEvents
  split <;> simp only [List.length_append, bitsliceFirstEvents, bitsliceLastEvents, decodedEvents_length] <;> decide +kernel

theorem bitslice_event_count (s : Arm64.State) : (bitsliceEvents s).length = 158 := by
  simp only [bitsliceEvents, List.length_append, decodedEvents_length, bitslice_body_event_count]
  rfl

attribute [local irreducible] runDecoded bitTransposeCode byteTransposeCode bitsliceInputCode bitsliceOutputCode

private theorem saved_mode (s : Arm64.State) (masks : TransposeMasks s) :
    (runDecoded bitTransposeCode s).readReg64 .x1 = s.readReg64 .x1 :=
  (bit_transpose_effect s masks).2.1 1 (by unfold outsideWords; decide)

theorem bitslice_bits_replay (base : BitVec 64) (s : Arm64.State) (masks : TransposeMasks s)
    (pc : s.pc = CtrRoutine.bitslice.address base + 0xe0#64)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    let out := runDecoded bitTransposeCode s
    CtrNativeRun base s (decodedEvents bitTransposeCode s) out ∧
      out.status = .Running ∧ out.pc = CtrRoutine.bitslice.address base + 0x260#64 ∧
      out.readReg64 .x1 = s.readReg64 .x1 := by
  obtain ⟨_, _, _, status, _, next⟩ := bit_transpose_effect s masks
  have running := status.trans live
  refine ⟨native_observed_fragment (routine := .bitslice) bitslice_native_bits_bound pc loaded running, running, ?_, saved_mode s masks⟩
  rw [next, pc, BitVec.add_assoc]
  rfl

theorem bitslice_bytes_replay (base : BitVec 64) (s : Arm64.State) (inverse : Bool)
    (pc : s.pc = CtrRoutine.bitslice.address base + BitVec.ofNat 64 (transposeByteOffset inverse))
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    let out := runDecoded byteTransposeCode s
    CtrNativeRun base s (decodedEvents byteTransposeCode s) out ∧
      out.status = .Running ∧ out.pc = s.pc + 192#64 ∧
      ∀ r, outsideWords r → out.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  obtain ⟨_, _, status, _, next⟩ := byte_transpose_effect s
  have running := status.trans live
  refine ⟨?_, running, next, byte_transpose_registers s⟩
  cases inverse
  · exact native_observed_fragment (routine := .bitslice) bitslice_native_forward_bytes_bound pc loaded running
  · exact native_observed_fragment (routine := .bitslice) bitslice_native_inverse_bytes_bound pc loaded running

theorem bitslice_select_replay (base : BitVec 64) (s : Arm64.State) (later : Bool)
    (pc : s.pc = CtrRoutine.bitslice.address base + (if later then 0x260#64 else 0x1c#64))
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    let out := s.setPC (s.pc + (if (s.readReg64 .x1 = 0#64) = (later = false) then 0xc4#64 else 4#64))
    CtrNativeRun base s (if later then bitsliceLastEvents s else bitsliceFirstEvents s) out := by
  cases later
  · have step := before_bit_transpose_step s
    have running : (runDecoded [beforeBitTranspose] s).status = .Running := by rw [step]; exact live
    have seen := native_observed_fragment (routine := .bitslice) bitslice_native_first_bound pc loaded running
    rw [step] at seen
    by_cases zero : s.readReg64 .x1 = 0#64 <;> simpa [zero] using seen
  · have step := after_bit_transpose_step s
    have running : (runDecoded [afterBitTranspose] s).status = .Running := by rw [step]; exact live
    have seen := native_observed_fragment (routine := .bitslice) bitslice_native_second_bound pc loaded running
    rw [step] at seen
    by_cases zero : s.readReg64 .x1 = 0#64 <;> simpa [zero] using seen

private theorem forward_body_state (s first bits selected : Arm64.State)
    (head : runDecoded [beforeBitTranspose] s = first) (skip : first.pc ≠ s.pc + 4#64)
    (body : runDecoded bitTransposeCode first = bits)
    (branch : runDecoded [afterBitTranspose] bits = selected) (fall : selected.pc = bits.pc + 4#64) :
    bitsliceBody s = runDecoded byteTransposeCode selected := by
  rw [bitslice_body_phases]
  dsimp only
  rw [head, if_neg skip, body, branch, if_pos fall]

private theorem inverse_body_state (s first bytes bits selected : Arm64.State)
    (head : runDecoded [beforeBitTranspose] s = first) (fall : first.pc = s.pc + 4#64)
    (swapped : runDecoded byteTransposeCode first = bytes) (body : runDecoded bitTransposeCode bytes = bits)
    (branch : runDecoded [afterBitTranspose] bits = selected) (skip : selected.pc ≠ bits.pc + 4#64) :
    bitsliceBody s = selected := by
  rw [bitslice_body_phases]
  dsimp only
  rw [head, if_pos fall, swapped, body, branch, if_neg skip]

private theorem forward_bits_replay (base : BitVec 64) (s : Arm64.State) (masks : TransposeMasks s)
    (pc : s.pc = CtrRoutine.bitslice.address base + 0x1c#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) (forward : s.readReg64 .x1 = 0#64) :
    let first := s.setPC (s.pc + 0xc4#64)
    let bits := runDecoded bitTransposeCode first
    CtrNativeRun base s (bitsliceFirstEvents s ++ decodedEvents bitTransposeCode first) bits ∧
      bits.status = .Running ∧ bits.pc = CtrRoutine.bitslice.address base + 0x260#64 ∧ bits.readReg64 .x1 = 0#64 := by
  let first := s.setPC (s.pc + 0xc4#64)
  have start := bitslice_select_replay base s false pc live loaded
  have jump : CtrNativeRun base s (bitsliceFirstEvents s) first := by simpa [forward] using start
  have atBits : first.pc = CtrRoutine.bitslice.address base + 0xe0#64 := by
    change s.pc + 0xc4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have firstMasks : TransposeMasks first := ⟨masks.distance7, masks.distance14, masks.distance28⟩
  obtain ⟨transform, bitLive, bitPC, mode⟩ :=
    bitslice_bits_replay base first firstMasks atBits live (jump.keeps_code loaded)
  exact ⟨jump.append transform, bitLive, bitPC, mode.trans forward⟩

private theorem forward_bytes_replay (base : BitVec 64) (s : Arm64.State)
    (pc : s.pc = CtrRoutine.bitslice.address base + 0x260#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) (forward : s.readReg64 .x1 = 0#64) :
    let selected := s.setPC (s.pc + 4#64)
    CtrNativeRun base s (bitsliceLastEvents s ++ decodedEvents byteTransposeCode selected)
      (runDecoded byteTransposeCode selected) := by
  let selected := s.setPC (s.pc + 4#64)
  have guard := bitslice_select_replay base s true pc live loaded
  have next : CtrNativeRun base s (bitsliceLastEvents s) selected := by simpa [forward] using guard
  have atBytes : selected.pc = CtrRoutine.bitslice.address base + BitVec.ofNat 64 (transposeByteOffset false) := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have swapped := (bitslice_bytes_replay base selected false atBytes live (next.keeps_code loaded)).1
  exact next.append swapped

private theorem bitslice_forward_replay (base : BitVec 64) (s : Arm64.State) (masks : TransposeMasks s)
    (pc : s.pc = CtrRoutine.bitslice.address base + 0x1c#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) (forward : s.readReg64 .x1 = 0#64) :
    CtrNativeRun base s (bitsliceBodyEvents s) (bitsliceBody s) := by
  let first := s.setPC (s.pc + 0xc4#64)
  let bits := runDecoded bitTransposeCode first
  let selected := bits.setPC (bits.pc + 4#64)
  obtain ⟨front, bitLive, bitPC, bitMode⟩ := forward_bits_replay base s masks pc live loaded forward
  have back := forward_bytes_replay base bits bitPC bitLive (front.keeps_code loaded) bitMode
  have initial : runDecoded [beforeBitTranspose] s = first := by
    rw [before_bit_transpose_step, if_pos forward]
  have second : runDecoded [afterBitTranspose] bits = selected := by rw [after_bit_transpose_step, if_pos bitMode]
  have output := forward_body_state s first bits selected initial (bitslice_branch_targets_distinct s.pc) rfl second rfl
  rw [output]
  simpa only [bitsliceBodyEvents, if_pos forward] using front.append back

private theorem bitslice_inverse_replay (base : BitVec 64) (s : Arm64.State) (masks : TransposeMasks s)
    (pc : s.pc = CtrRoutine.bitslice.address base + 0x1c#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) (inverse : s.readReg64 .x1 ≠ 0#64) :
    CtrNativeRun base s (bitsliceBodyEvents s) (bitsliceBody s) := by
  let first := s.setPC (s.pc + 4#64)
  let bytes := runDecoded byteTransposeCode first
  let bits := runDecoded bitTransposeCode bytes
  let selected := bits.setPC (bits.pc + 0xc4#64)
  have initial : runDecoded [beforeBitTranspose] s = first := by
    rw [before_bit_transpose_step, if_neg inverse]
  have start := bitslice_select_replay base s false pc live loaded
  have step : CtrNativeRun base s (bitsliceFirstEvents s) first := by simpa [inverse] using start
  have atBytes : first.pc = CtrRoutine.bitslice.address base + BitVec.ofNat 64 (transposeByteOffset true) := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  obtain ⟨swapped, bytesLive, bytePC, regs⟩ :=
    bitslice_bytes_replay base first true atBytes live (step.keeps_code loaded)
  have pass := step.append swapped
  have atBits : bytes.pc = CtrRoutine.bitslice.address base + 0xe0#64 := by
    rw [bytePC, atBytes, BitVec.add_assoc]
    rfl
  have bytesMasks : TransposeMasks bytes :=
    ⟨(regs 11 (by unfold outsideWords; decide)).trans masks.distance7,
      (regs 12 (by unfold outsideWords; decide)).trans masks.distance14,
      (regs 13 (by unfold outsideWords; decide)).trans masks.distance28⟩
  obtain ⟨transformed, bitLive, bitPC, mode⟩ :=
    bitslice_bits_replay base bytes bytesMasks atBits bytesLive (pass.keeps_code loaded)
  have body := pass.append transformed
  have bitMode : bits.readReg64 .x1 ≠ 0#64 := by
    intro impossible
    exact inverse ((mode.trans (regs 1 (by unfold outsideWords; decide))).symm.trans impossible)
  have guard := bitslice_select_replay base bits true bitPC bitLive (body.keeps_code loaded)
  have last : CtrNativeRun base bits (bitsliceLastEvents bits) selected := by simpa [bitMode] using guard
  have second : runDecoded [afterBitTranspose] bits = selected := by rw [after_bit_transpose_step, if_neg bitMode]
  have output := inverse_body_state s first bytes bits selected initial rfl rfl rfl second
    (bitslice_branch_targets_distinct bits.pc)
  rw [output]
  simpa only [bitsliceBodyEvents, if_neg inverse] using body.append last

theorem bitslice_body_replay (base : BitVec 64) (s : Arm64.State) (masks : TransposeMasks s)
    (pc : s.pc = CtrRoutine.bitslice.address base + 0x1c#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (bitsliceBodyEvents s) (bitsliceBody s) := by
  by_cases forward : s.readReg64 .x1 = 0#64
  · exact bitslice_forward_replay base s masks pc live loaded forward
  · exact bitslice_inverse_replay base s masks pc live loaded forward

theorem bitslice_native_observed (base : BitVec 64) (s : Arm64.State) (reads : BitsliceReads s)
    (writes : ∀ i : Fin 8, s.mem.canWrite (bitsliceBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (pc : s.pc = CtrRoutine.bitslice.address base) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (bitsliceEvents s) (executeBitslice s) := by
  let input := runDecoded bitsliceInputCode s
  let body := bitsliceBody input
  obtain ⟨_, masks, _, _, _, _, inputLive, _, inputPC⟩ := bitslice_load_effect s reads
  have beginLive : input.status = .Running := inputLive.trans live
  have atBody : input.pc = CtrRoutine.bitslice.address base + 0x1c#64 := inputPC.trans (congrArg (· + 0x1c#64) pc)
  have entry : s.pc = CtrRoutine.bitslice.address base + BitVec.ofNat 64 0 := pc.trans (BitVec.add_zero _).symm
  have read := native_observed_fragment (routine := .bitslice) bitslice_io_bound.1 entry loaded beginLive
  have transform := bitslice_body_replay base input masks atBody beginLive (read.keeps_code loaded)
  have path := read.append transform
  have atStore : body.pc = CtrRoutine.bitslice.address base + 0x324#64 := by
    rw [(bitslice_body_effect input masks).2.2.2.2.2, atBody, BitVec.add_assoc]
    rfl
  have finished : (runDecoded bitsliceOutputCode body).status = .Running := (bitslice_effect s reads writes).2.2.2.trans live
  have write := native_observed_fragment (routine := .bitslice) bitslice_io_bound.2 atStore (path.keeps_code loaded) finished
  exact path.append write

theorem bitslice_native_replay (base : BitVec 64) (s : Arm64.State) (reads : BitsliceReads s)
    (writes : ∀ i : Fin 8, s.mem.canWrite (bitsliceBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (pc : s.pc = CtrRoutine.bitslice.address base) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (executeBitslice s) :=
  ⟨bitsliceEvents s, bitslice_native_observed base s reads writes pc live loaded⟩

end Crypto.AES128CTR.ARM64
