import Proofs.Poly1305.RISCV64AeadEmit
import Proofs.Poly1305.RISCV64AeadCipherIO

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Access)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_read_of_bytes
  caller_outside_delta read8_of_cell write64_cells_outside address_delta)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.ChaCha20 (readBytes)

structure AuthenticationInputs {base mode} (call : AeadInvocation base mode)
    (ciphertext : ByteArray) (s : CPU) : Prop where
  arguments : GateArguments call s
  count : s.reg 22#5 = BitVec.ofNat 64 (cipherCount call)
  pointer : s.reg 23#5 = ciphertextAddress call
  length : ciphertext.size = cipherCount call
  contents : messageAt s.mem (ciphertextAddress call) (cipherCount call) = ciphertext

def aeadKeyWords (s : CPU) (block : Arm64.Memory) : KeyWords := readKeyWords block (aeadWorkspace s)

private theorem aad_payload_extent {base mode} (call : AeadInvocation base mode) :
    (aeadPayload (aeadAad call.cpu call.aad).base call.aad).Valid := by
  have whole := call.extent (aeadAad call.cpu call.aad) (by simp [aeadInputs])
  change (aeadAad call.cpu call.aad).base.toNat + call.aad.size ≤ 2 ^ 64 at whole
  obtain ⟨_, _, _, _⟩ := call.aadLayout
  change ((aeadAad call.cpu call.aad).base + BitVec.ofNat 64 call.aad.offset).toNat + call.aad.bytes.size ≤ 2 ^ 64
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have offset := Nat.mod_le call.aad.offset (2 ^ 64)
  have address := Nat.mod_le ((aeadAad call.cpu call.aad).base.toNat + call.aad.offset % 2 ^ 64) (2 ^ 64)
  omega

private theorem aad_off_stack {base mode} (call : AeadInvocation base mode) (i : Nat) (hi : i < call.aad.bytes.size) :
    ¬ (aeadStack call.cpu).Contains (aadAddress call + BitVec.ofNat 64 i) := by
  intro hit
  have member : aeadAad call.cpu call.aad ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
  have fit : call.aad.offset + i < call.aad.size := by
    obtain ⟨_, _, _, _⟩ := call.aadLayout
    omega
  have inside := caller_region_contains_offset _ (call.extent _ member) (call.aad.offset + i) fit
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at inside
  exact call.stackInputs _ member _ ⟨hit, inside⟩

private theorem cipher_off_stack {base mode} (call : AeadInvocation base mode)
    (capacity : mode.required call.text.bytes ≤ call.capacity) (i : Nat) (hi : i < cipherCount call) :
    ¬ (aeadStack call.cpu).Contains (ciphertextAddress call + BitVec.ofNat 64 i) := by
  intro hit
  cases mode
  · exact call.stackOutput _ ⟨hit, call.target_contains capacity i hi⟩
  · exact call.stackInputs _ (by simp [aeadInputs]) _ ⟨hit, call.source_contains i hi⟩

private theorem cipher_read {base mode} (call : AeadInvocation base mode)
    (capacity : mode.required call.text.bytes ≤ call.capacity) (i w : Nat) (bound : i + w ≤ cipherCount call) :
    call.cpu.mem.canRead (ciphertextAddress call + BitVec.ofNat 64 i) w = true := by
  apply caller_read_of_bytes
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  cases mode
  · change i + w ≤ call.text.bytes.size at bound
    exact call.ciphertextRead rfl capacity (i + j) (by omega)
  · exact call.source_read (i + j) (by omega)

private theorem cipher_aligned {base mode} (call : AeadInvocation base mode) :
    (ciphertextAddress call).toNat % 8 = 0 := by
  cases mode
  · exact aligned_add (aeadOutput call.cpu call.capacity).base 24#64 call.outputAlign (by decide)
  · have off := call.textLayout.2.1
    exact aligned_add (aeadText call.cpu call.text).base (BitVec.ofNat 64 call.text.offset) call.textAlign
      (by rw [BitVec.toNat_ofNat]; omega)

private theorem far_for_absorb {base mode} (call : AeadInvocation base mode) (p : Word)
    (off : 432 ≤ (p - (aeadStack call.cpu).base).toNat) :
    24 ≤ (p - aeadAbsorbFloor call.cpu).toNat ∧ 24 ≤ (p - aeadStatePtr call.cpu).toNat := by
  rw [aeadAbsorbFloor, aead_state_address, copy_offset_distance _ _ 240 (by omega),
    copy_offset_distance _ _ 336 (by omega)]
  omega

private theorem aead_control_far (s : CPU) (p : Word) (off : 288 ≤ (p - (aeadStack s).base).toNat) :
    16 ≤ (p - aeadWorkspace s).toNat := by
  rw [aead_workspace, copy_offset_distance _ _ 272 (by omega)]
  omega

private theorem aead_control_off_state (s : CPU) (i : Nat) (fit : i < 64) :
    16 ≤ (aeadStatePtr s + BitVec.ofNat 64 i - aeadWorkspace s).toNat := by
  rw [aead_state_address, aead_workspace, sub_stack_offset _ 336 i 272 (by omega) (by decide)]
  omega

private theorem absorb_ret_pc (mode : AeadMode) (base : Word) :
    resume base (absorbLabel mode .associated) =
      routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (absorbArgsOffset mode .ciphertext) ∧
    resume base (absorbLabel mode .ciphertext) =
      routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (absorbArgsOffset mode .lengths) ∧
    resume base (absorbLabel mode .lengths) =
      routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (emitArgsOffset mode) := by
  cases mode <;>
    simp only [resume, callPC, absorbLabel, absorbArgsOffset, emitArgsOffset, CallLabel.caller, aeadRoutine,
      encoding, BitVec.add_assoc] <;> exact ⟨rfl, rfl, rfl⟩

theorem AuthenticationInputs.preserved {base mode call ciphertext s t}
    (before : @AuthenticationInputs base mode call ciphertext s)
    (held : ∀ r ∈ heldRegisters, t.reg r = s.reg r)
    (data : messageAt t.mem (ciphertextAddress call) (cipherCount call) =
      messageAt s.mem (ciphertextAddress call) (cipherCount call)) : AuthenticationInputs call ciphertext t := by
  have checked : ∀ r ∈ argumentRegisters, r ∈ heldRegisters := by decide +kernel
  exact ⟨before.arguments.preserved (fun r h => held r (checked _ h)),
    (held _ (by decide)).trans before.count, (held _ (by decide)).trans before.pointer, before.length,
    data.trans before.contents⟩

def absorbTraceRegisters {base mode} (call : AeadInvocation base mode) : AbsorbPart → List (Reg × Word)
  | .associated => [(2#5, aeadWorkspace call.cpu), (20#5, (aeadAad call.cpu call.aad).base)]
  | .ciphertext => [(2#5, aeadWorkspace call.cpu)]
  | .lengths => [(2#5, aeadWorkspace call.cpu), (20#5, (aeadAad call.cpu call.aad).base)]

def absorbTraceSource {base mode} (call : AeadInvocation base mode) : AbsorbPart → Word
  | .associated => aadAddress call
  | .ciphertext => ciphertextAddress call
  | .lengths => lengthsAddress call.cpu

def absorbTraceSize {base mode} (call : AeadInvocation base mode) : AbsorbPart → Nat
  | .associated => call.aad.bytes.size
  | .ciphertext => cipherCount call
  | .lengths => 16

structure AbsorbTrace {base mode} (call : AeadInvocation base mode) (part : AbsorbPart)
    (args body : List (List Access)) : Prop where
  arguments : FragmentTrace (absorbArgs part)
    (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (absorbArgsOffset mode part))
    (absorbTraceRegisters call part) args
  call : AbsorbCallTrace base (absorbLabel mode part) (aeadWorkspace call.cpu) (aeadStatePtr call.cpu)
    (absorbTraceSource call part) (absorbTraceSize call part) body

structure AuthenticationTrace {base mode} (call : AeadInvocation base mode)
    (first events : List (List Access)) : Prop where
  parts : ∃ aArgs aCall cArgs cCall lArgs lCall, events = first ++ aArgs ++ aCall ++ cArgs ++ cCall ++ lArgs ++ lCall ∧
    AbsorbTrace call .associated aArgs aCall ∧ AbsorbTrace call .ciphertext cArgs cCall ∧ AbsorbTrace call .lengths lArgs lCall

set_option maxRecDepth 8192 in
set_option maxHeartbeats 17000000 in
theorem aead_authenticate_data {base mode} (call : AeadInvocation base mode) {s first block ciphertext}
    (prior : AeadReplay mode base call.cpu first s)
    (ready : AbsorbSetup call .associated s) (input : AuthenticationInputs call ciphertext s)
    (capacity : mode.required call.text.bytes ≤ call.capacity)
    (state : AeadPolyState s.mem (aeadStatePtr call.cpu) (aeadKeyWords call.cpu block) 0) :
    ∃ out events, AeadReplay mode base call.cpu events out ∧ AuthenticationInputs call ciphertext out ∧
      out.pc = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (emitArgsOffset mode) ∧
      AeadPolyState out.mem (aeadStatePtr call.cpu) (aeadKeyWords call.cpu block)
        (aeadAccumulator (initWord (aeadKeyWords call.cpu block) 3).toNat
          (initWord (aeadKeyWords call.cpu block) 4).toNat call.aad.bytes ciphertext) ∧
      (∀ p, 432 ≤ (p - (aeadStack call.cpu).base).toNat → out.mem.cells p = s.mem.cells p) ∧
      AuthenticationTrace call first events := by
  obtain ⟨argsA, memA⟩ := prepare_associated call prior ready input.arguments.aad
  have aadAligned : (aadAddress call).toNat % 8 = 0 := by
    have off := call.aadLayout.2.1
    exact aligned_add (aeadAad call.cpu call.aad).base (BitVec.ofNat 64 call.aad.offset) call.aadAlign
      (by rw [BitVec.toNat_ofNat]; omega)
  have readA := caller_region_read call.cpu.mem (aeadPayload (aeadAad call.cpu call.aad).base call.aad)
    (aad_payload_extent call) (call.inputRead _ (by simp [aeadReads, aeadAad]))
  have awayA (i : Nat) (hi : i < call.aad.bytes.size) := call.stack_distance _ 240 (by decide) (aad_off_stack call i hi)
  have stateA : AeadPolyState (execute aeadAadArgs s).mem (aeadStatePtr call.cpu) (aeadKeyWords call.cpu block) 0 := by
    apply state.preserved
    intro i hi
    rw [memA]
    exact aead_control_memory_outside _ _ _ _ (aead_control_off_state _ _ hi)
  obtain ⟨u, preA, eventsA, ranA, fragmentA, retA, _, accA, heldA, frameA, proofA⟩ :=
    absorb_prepared call .associated prior ready argsA stateA aadAligned readA
      (fun i hi => (by decide : 24 ≤ 544 - 240).trans (awayA i hi))
  have msgA := encoded_payload_data (prior.aad_encoding call)
  change messageAt s.mem (aadAddress call) call.aad.bytes.size = _ at msgA
  change AeadPolyState u.mem _ _ (nativeAbsorb _ _ 0
    (messageChunks (messageAt (execute aeadAadArgs s).mem (aadAddress call) call.aad.bytes.size)) true) at accA
  have msgA' : messageAt (execute aeadAadArgs s).mem (aadAddress call) call.aad.bytes.size = call.aad.bytes := by
    refine Eq.trans ?_ msgA
    apply messageAt_congr
    intro i hi
    rw [memA]
    apply read8_of_cell
    apply aead_control_memory_outside
    exact aead_control_far _ _ ((by decide : 288 ≤ 544).trans
      (caller_outside_delta _ call.stackExtent _ (aad_off_stack call i hi)))
  rw [msgA'] at accA
  have keptA (p : Word) (off : 432 ≤ (p - (aeadStack call.cpu).base).toNat) : u.mem.cells p = s.mem.cells p := by
    rw [frameA p (far_for_absorb call p off).1 (far_for_absorb call p off).2]
    change (execute aeadAadArgs s).mem.cells p = s.mem.cells p
    rw [memA]
    exact aead_control_memory_outside _ _ _ _ (aead_control_far _ _ (by omega))
  have ctAway (i : Nat) (hi : i < cipherCount call) :
      432 ≤ (ciphertextAddress call + BitVec.ofNat 64 i - (aeadStack call.cpu).base).toNat :=
    (by decide : 432 ≤ 544).trans (caller_outside_delta _ call.stackExtent _ (cipher_off_stack call capacity i hi))
  have sameA : messageAt u.mem (ciphertextAddress call) (cipherCount call) =
      messageAt s.mem (ciphertextAddress call) (cipherCount call) :=
    messageAt_congr (fun i hi => read8_of_cell _ (keptA _ (ctAway i hi)))
  have inputA := input.preserved heldA sameA
  have setupC : AbsorbSetup call .ciphertext u :=
    ⟨retA.returns.trans (absorb_ret_pc mode base).1, inputA.arguments.stack⟩
  have count : (u.reg 22#5).toNat = cipherCount call := by
    rw [inputA.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cipher_count_fits call)]
  obtain ⟨argsC, memC⟩ := prepare_ciphertext call ranA setupC inputA.pointer count
  have awayC (i : Nat) (hi : i < cipherCount call) :=
    (far_for_absorb call _ (ctAway i hi)).1
  have stateC : AeadPolyState (execute aeadDataArgs u).mem (aeadStatePtr call.cpu) (aeadKeyWords call.cpu block)
      (nativeAbsorb (initWord (aeadKeyWords call.cpu block) 3).toNat (initWord (aeadKeyWords call.cpu block) 4).toNat 0 (messageChunks call.aad.bytes) true) := by
    apply accA.preserved
    intro i hi
    rw [memC]
    exact aead_control_memory_outside _ _ _ _ (aead_control_off_state _ _ hi)
  obtain ⟨v, preC, eventsC, ranC, fragmentC, retC, _, accC, heldC, frameC, proofC⟩ :=
    absorb_prepared call .ciphertext ranA setupC argsC stateC (cipher_aligned call) (cipher_read call capacity) awayC
  change AeadPolyState v.mem _ _ (nativeAbsorb _ _ _
    (messageChunks (messageAt (execute aeadDataArgs u).mem (ciphertextAddress call) (cipherCount call))) true) at accC
  have msgC : messageAt (execute aeadDataArgs u).mem (ciphertextAddress call) (cipherCount call) = ciphertext := by
    rw [← inputA.contents]
    apply messageAt_congr
    intro i hi
    rw [memC]
    apply read8_of_cell
    exact aead_control_memory_outside _ _ _ _ (aead_control_far _ _ (by have := ctAway i hi; omega))
  rw [msgC] at accC
  have keptC (p : Word) (off : 432 ≤ (p - (aeadStack call.cpu).base).toNat) : v.mem.cells p = u.mem.cells p := by
    rw [frameC p (far_for_absorb call p off).1 (far_for_absorb call p off).2]
    change (execute aeadDataArgs u).mem.cells p = u.mem.cells p
    rw [memC]
    exact aead_control_memory_outside _ _ _ _ (aead_control_far _ _ (by omega))
  have sameC : messageAt v.mem (ciphertextAddress call) (cipherCount call) =
      messageAt u.mem (ciphertextAddress call) (cipherCount call) :=
    messageAt_congr (fun i hi => read8_of_cell _ (keptC _ (ctAway i hi)))
  have inputC := inputA.preserved heldC sameC
  have setupL : AbsorbSetup call .lengths v :=
    ⟨retC.returns.trans (absorb_ret_pc mode base).2.1, inputC.arguments.stack⟩
  obtain ⟨argsL, memL⟩ := prepare_lengths call ranC setupL inputC.arguments.aad
  have addressL : lengthsAddress call.cpu = (aeadStack call.cpu).base + 400#64 := by
    rw [lengthsAddress, aead_workspace, BitVec.add_assoc]
    rfl
  have nextL : lengthsAddress call.cpu + 8#64 = (aeadStack call.cpu).base + 408#64 := by
    rw [addressL, BitVec.add_assoc]
    rfl
  have notLength (p : Word) (off : 432 ≤ (p - (aeadStack call.cpu).base).toNat) :
      (execute aeadLengthsArgs v).mem.cells p = v.mem.cells p := by
    rw [memL, aead_control_memory_outside _ _ _ _ (aead_control_far _ _ (by omega)),
      write64_cells_outside, write64_cells_outside]
    · rw [addressL, copy_offset_distance _ _ 400 (by omega)]; omega
    · rw [nextL, copy_offset_distance _ _ 408 (by omega)]; omega
  have stateL : AeadPolyState (execute aeadLengthsArgs v).mem (aeadStatePtr call.cpu) (aeadKeyWords call.cpu block)
      (nativeAbsorb (initWord (aeadKeyWords call.cpu block) 3).toNat (initWord (aeadKeyWords call.cpu block) 4).toNat (nativeAbsorb (initWord (aeadKeyWords call.cpu block) 3).toNat (initWord (aeadKeyWords call.cpu block) 4).toNat 0 (messageChunks call.aad.bytes) true) (messageChunks ciphertext) true) := by
    apply accC.preserved
    intro i hi
    rw [memL, aead_control_memory_outside _ _ _ _ (aead_control_off_state _ _ hi),
      write64_cells_outside, write64_cells_outside]
    · rw [aead_state_address, addressL, sub_stack_offset _ 336 i 400 (by omega) (by decide)]; omega
    · rw [aead_state_address, nextL, sub_stack_offset _ 336 i 408 (by omega) (by decide)]; omega
  have alignL : (lengthsAddress call.cpu).toNat % 8 = 0 :=
    aligned_add _ 128#64 (aead_workspace_aligned call) (by decide)
  have readL (i w : Nat) (fits : i + w ≤ 16) :
      call.cpu.mem.canRead (lengthsAddress call.cpu + BitVec.ofNat 64 i) w = true := by
    rw [addressL, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.stack_canRead (400 + i) w (by omega)
  have awayL (i : Nat) (hi : i < 16) : 24 ≤
      (lengthsAddress call.cpu + BitVec.ofNat 64 i - aeadAbsorbFloor call.cpu).toNat := by
    rw [addressL, aeadAbsorbFloor, sub_stack_offset _ 400 i 240 (by omega) (by decide)]
    omega
  have counts := (ranC.aad_source call inputC.arguments.aad).2
  let written := execute aeadLengthsArgs v
  have controlOffLength (i : Nat) (fit : i < 16) :
      16 ≤ (lengthsAddress call.cpu + BitVec.ofNat 64 i - aeadWorkspace call.cpu).toNat := by
    rw [addressL, aead_workspace, sub_stack_offset _ 400 i 272 (by omega) (by decide)]
    omega
  have writtenWords (i : Nat) (fit : i < 2) :
      written.mem.read64 (lengthsAddress call.cpu + BitVec.ofNat 64 (8 * i)) =
        ((v.mem.write64 (lengthsAddress call.cpu) (aadCount v)).write64 (lengthsAddress call.cpu + 8#64)
          (v.reg 22#5)).read64 (lengthsAddress call.cpu + BitVec.ofNat 64 (8 * i)) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show written.mem = (execute aeadLengthsArgs v).mem from rfl, memL]
    exact aead_control_memory_outside _ _ _ _ (controlOffLength _ (by have := j.isLt; omega))
  have lo : written.mem.read64 (lengthsAddress call.cpu) = BitVec.ofNat 64 call.aad.bytes.size := by
    have separate : ∀ i j : Fin 8, lengthsAddress call.cpu + BitVec.ofNat 64 i.val ≠
        (lengthsAddress call.cpu + 8#64) + BitVec.ofNat 64 j.val := by
      intro i j
      have distinct := Crypto.Keccak256.wordAddress_ne_of_bounds (stack := lengthsAddress call.cpu)
        (i := 0) (j := 1) (by decide) (by decide) (by decide) i j
      change lengthsAddress call.cpu + 0#64 + BitVec.ofNat 64 i.val ≠
        lengthsAddress call.cpu + 8#64 + BitVec.ofNat 64 j.val at distinct
      simpa only [BitVec.add_zero] using distinct
    have w := writtenWords 0 (by decide)
    simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at w
    rw [w, Crypto.Keccak256.readWord_write_outside _ _ _ _ separate, Crypto.Keccak256.readWord_write_same, counts]
  have hi : written.mem.read64 (lengthsAddress call.cpu + 8#64) = BitVec.ofNat 64 ciphertext.size := by
    rw [show written.mem.read64 (lengthsAddress call.cpu + 8#64) = _ from writtenWords 1 (by decide),
      Crypto.Keccak256.readWord_write_same, inputC.count, inputC.length]
  have lengthBlock := aead_length_block_bytes written.mem (lengthsAddress call.cpu) call.aad.bytes ciphertext
    call.aad_count_fits (by rw [input.length]; exact cipher_count_fits call) lo hi
  obtain ⟨w, preL, eventsL, ranL, fragmentL, retL, _, accL, heldL, frameL, proofL⟩ :=
    absorb_prepared call .lengths ranC setupL argsL stateL alignL readL awayL
  change AeadPolyState w.mem _ _ (nativeAbsorb _ _ _
    (messageChunks (messageAt written.mem (lengthsAddress call.cpu) 16)) true) at accL
  rw [lengthBlock] at accL
  have keptL (p : Word) (off : 432 ≤ (p - (aeadStack call.cpu).base).toNat) : w.mem.cells p = v.mem.cells p :=
    (frameL p (far_for_absorb call p off).1 (far_for_absorb call p off).2).trans (notLength p off)
  have sameL : messageAt w.mem (ciphertextAddress call) (cipherCount call) =
      messageAt v.mem (ciphertextAddress call) (cipherCount call) :=
    messageAt_congr (fun i hi => read8_of_cell _ (keptL _ (ctAway i hi)))
  refine ⟨w, _, ranL, inputC.preserved heldL sameL, retL.returns.trans (absorb_ret_pc mode base).2.2,
    accL, fun p hi => (keptL p hi).trans ((keptC p hi).trans (keptA p hi)), ?_⟩
  refine ⟨preA, eventsA, preC, eventsC, preL, eventsL, rfl, ⟨?_, proofA⟩, ⟨?_, proofC⟩, ⟨?_, proofL⟩⟩
  · apply FragmentTrace.of_replay fragmentA ready.pc
    intro pair member
    simp only [absorbTraceRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact input.arguments.stack
    · exact input.arguments.aad
  · apply FragmentTrace.of_replay fragmentC setupC.pc
    intro pair member
    obtain rfl := List.mem_singleton.mp member
    exact inputA.arguments.stack
  · apply FragmentTrace.of_replay fragmentL setupL.pc
    intro pair member
    simp only [absorbTraceRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact inputC.arguments.stack
    · exact inputC.arguments.aad

end Crypto.Poly1305.RISCV64
