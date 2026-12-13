import Proofs.Poly1305.X86AeadEmit
import Proofs.Poly1305.X86AeadCipherIO

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell write64_cells_outside address_delta DataAccess)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64 (Event byteView byteView_read byteView_read64 byteView_write64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)

structure AuthenticationInputs {base mode} (call : AeadInvocation base mode)
    (ciphertext : ByteArray) (s : Cpu) : Prop where
  registers : inputRegisters call s
  stack : s.regs.get .rsp = aeadWorkspace call.cpu
  live : s.ms = none
  pointer : cipherSource .openPacket s = ciphertextAddress call
  length : ciphertext.size = cipherCount call
  contents : messageAt (byteView s.mem) (ciphertextAddress call) (cipherCount call) = ciphertext

def aeadKeyWords (s : Cpu) (block : Arm64.Memory) : KeyWords := readKeyWords block (aeadWorkspace s)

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
  have fit : call.aad.offset + i < call.aad.size := by obtain ⟨_, _, _, _⟩ := call.aadLayout; omega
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
    (capacity : mode.required call.text.bytes ≤ call.capacity) (i : Nat) (hi : i < cipherCount call) :
    Readable call.authority (ciphertextAddress call + BitVec.ofNat 64 i) := by
  cases mode
  · exact call.ciphertextRead rfl capacity i hi
  · exact call.source_read i hi

private theorem far_for_absorb {base mode} (call : AeadInvocation base mode) (p : Word)
    (off : 296 ≤ (p - (aeadStack call.cpu).base).toNat) :
    80 ≤ (p - aeadAbsorbFloor call.cpu).toNat ∧ 24 ≤ (p - aeadStatePtr call.cpu).toNat := by
  rw [aeadAbsorbFloor, aead_state_address, copy_offset_distance _ _ 56 (by omega),
    copy_offset_distance _ _ 200 (by omega)]
  omega

private theorem read_of_view_cell (m before : Mem) (p : Word)
    (cell : (byteView m).cells p = (byteView before).cells p) : m.read p = before.read p := by
  simpa only [Crypto.X86_64.byteView_read] using
    (read8_of_cell (m := byteView m) (before := byteView before) p cell)

private theorem aead_control_far (s : Cpu) (p : Word) (off : 152 ≤ (p - (aeadStack s).base).toNat) :
    16 ≤ (p - aeadWorkspace s).toNat := by
  rw [aead_workspace, copy_offset_distance _ _ 136 (by omega)]
  omega

private theorem aead_control_off_state (s : Cpu) (i : Nat) (fit : i < 64) :
    16 ≤ (aeadStatePtr s + BitVec.ofNat 64 i - aeadWorkspace s).toNat := by
  rw [aead_state_address, aead_workspace, sub_stack_offset _ 200 i 136 (by omega) (by decide)]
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
    (stack : t.regs.get .rsp = aeadWorkspace call.cpu) (live : t.ms = none)
    (held : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i))
    (kept : ∀ p, 296 ≤ (p - (aeadStack call.cpu).base).toNat → t.mem.read p = s.mem.read p)
    (ctAway : ∀ i < cipherCount call,
      296 ≤ (ciphertextAddress call + BitVec.ofNat 64 i - (aeadStack call.cpu).base).toNat) :
    AuthenticationInputs call ciphertext t := by
  refine ⟨before.registers.preserved held, stack, live, ?_, before.length, ?_⟩
  · rw [← before.pointer, cipherSource, cipherSource, stack, before.stack, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    apply congrArg (fun b => some (none, b))
    apply kept
    rw [aead_workspace, BitVec.add_assoc (aeadStack call.cpu).base 136#64 160#64]
    change 296 ≤ (((aeadStack call.cpu).base + 296#64) + BitVec.ofNat 64 j.val - (aeadStack call.cpu).base).toNat
    rw [BitVec.add_assoc, address_delta, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
    have := j.isLt
    omega
  · rw [← before.contents]
    apply messageAt_congr
    intro i hi
    simp only [byteView_read, kept _ (ctAway i hi)]

def absorbTraceData {base mode} (call : AeadInvocation base mode) : AbsorbPart → List DataAccess
  | .associated => [readWord ((aeadAad call.cpu call.aad).base + 8#64),
      readWord ((aeadAad call.cpu call.aad).base + 16#64),
      writeWord (aeadWorkspace call.cpu), writeWord (aeadWorkspace call.cpu + 8#64)]
  | .ciphertext => [readWord (aeadWorkspace call.cpu + 160#64),
      writeWord (aeadWorkspace call.cpu), writeWord (aeadWorkspace call.cpu + 8#64)]
  | .lengths => [readWord ((aeadAad call.cpu call.aad).base + 16#64), writeWord (aeadWorkspace call.cpu + 128#64),
      writeWord (aeadWorkspace call.cpu + 136#64),
      writeWord (aeadWorkspace call.cpu), writeWord (aeadWorkspace call.cpu + 8#64)]

def absorbTraceSource {base mode} (call : AeadInvocation base mode) : AbsorbPart → Word
  | .associated => aadAddress call
  | .ciphertext => ciphertextAddress call
  | .lengths => lengthsAddress call.cpu

def absorbTraceSize {base mode} (call : AeadInvocation base mode) : AbsorbPart → Nat
  | .associated => call.aad.bytes.size
  | .ciphertext => cipherCount call
  | .lengths => 16

structure AbsorbTrace {base mode} (call : AeadInvocation base mode) (part : AbsorbPart) (args events : List Event) : Prop where
  arguments : FragmentTrace (absorbArgs part) (routineAddress base (aeadRoutine mode) +
    BitVec.ofNat 64 (absorbArgsOffset mode part)) (absorbTraceData call part) args
  call : AbsorbCallTrace base (absorbLabel mode part) (aeadWorkspace call.cpu) (aeadStatePtr call.cpu)
    (absorbTraceSource call part) (absorbTraceSize call part) events

structure AuthenticationTrace {base mode} (call : AeadInvocation base mode) (first events : List Event) : Prop where
  parts : ∃ argA callA argC callC argL callL,
    events = first ++ argA ++ callA ++ argC ++ callC ++ argL ++ callL ∧
    AbsorbTrace call .associated argA callA ∧ AbsorbTrace call .ciphertext argC callC ∧ AbsorbTrace call .lengths argL callL

set_option maxRecDepth 8192 in
set_option maxHeartbeats 21000000 in
theorem aead_authenticate_data {base mode} (call : AeadInvocation base mode) {s first block ciphertext}
    (prior : AeadReplay mode base call.authority call.cpu first s)
    (ready : AbsorbSetup call .associated s) (input : AuthenticationInputs call ciphertext s)
    (capacity : mode.required call.text.bytes ≤ call.capacity)
    (state : AeadPolyState (byteView s.mem) (aeadStatePtr call.cpu) (aeadKeyWords call.cpu block) 0) :
    ∃ out events, AeadReplay mode base call.authority call.cpu events out ∧ AuthenticationInputs call ciphertext out ∧
      out.rip = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (emitArgsOffset mode) ∧
      AeadPolyState (byteView out.mem) (aeadStatePtr call.cpu) (aeadKeyWords call.cpu block)
        (aeadAccumulator (initWord (aeadKeyWords call.cpu block) 3).toNat
          (initWord (aeadKeyWords call.cpu block) 4).toNat call.aad.bytes ciphertext) ∧
      (∀ p, 296 ≤ (p - (aeadStack call.cpu).base).toNat → out.mem.read p = s.mem.read p) ∧ AuthenticationTrace call first events := by
  obtain ⟨argsA, memA⟩ := prepare_associated call prior ready input.registers.2.2.2.1
  have readA (i : Nat) (hi : i < call.aad.bytes.size) : Readable call.authority (aadAddress call + BitVec.ofNat 64 i) :=
    call.inputRead _ (by simp [aeadReads, aeadAad]) _
      (caller_region_contains_offset _ (aad_payload_extent call) i hi)
  have awayA (i : Nat) (hi : i < call.aad.bytes.size) :=
    (by decide : 80 ≤ 352 - 56).trans (call.stack_distance _ 56 (by decide) (aad_off_stack call i hi))
  have stateA : AeadPolyState (byteView (execute aeadAadArgs s).mem) (aeadStatePtr call.cpu) (aeadKeyWords call.cpu block) 0 := by
    apply state.preserved
    intro i hi
    rw [memA]
    exact aead_control_memory_outside _ _ _ _ (aead_control_off_state _ _ hi)
  obtain ⟨u, preA, bodyA, ranA, codeA, retA, _, accA, heldA, frameA, traceA⟩ :=
    absorb_prepared call .associated prior ready argsA stateA readA awayA
  have msgA := encoded_payload_data (prior.aad_encoding call)
  change messageAt (byteView s.mem) (aadAddress call) call.aad.bytes.size = _ at msgA
  change AeadPolyState (byteView u.mem) _ _ (nativeAbsorb _ _ 0
    (messageChunks (messageAt (byteView (execute aeadAadArgs s).mem) (aadAddress call) call.aad.bytes.size)) true) at accA
  have msgA' : messageAt (byteView (execute aeadAadArgs s).mem) (aadAddress call) call.aad.bytes.size = call.aad.bytes := by
    refine Eq.trans ?_ msgA
    apply messageAt_congr
    intro i hi
    rw [memA]
    apply read8_of_cell
    apply aead_control_memory_outside
    exact aead_control_far _ _ ((by decide : 152 ≤ 352).trans
      (caller_outside_delta _ call.stackExtent _ (aad_off_stack call i hi)))
  rw [msgA'] at accA
  have keptA (p : Word) (off : 296 ≤ (p - (aeadStack call.cpu).base).toNat) : u.mem.read p = s.mem.read p := by
    refine (frameA p (far_for_absorb call p off).1 (far_for_absorb call p off).2).trans ?_
    exact (congrArg (fun mem : Mem => mem.read p) memA).trans
      (read_of_view_cell (aeadControlMemory s.mem (aeadWorkspace call.cpu) (aadCount s)) s.mem p
        (aead_control_memory_outside s.mem (aeadWorkspace call.cpu) (aadCount s) p
          (aead_control_far call.cpu p (by omega))))
  have ctAway (i : Nat) (hi : i < cipherCount call) :
      296 ≤ (ciphertextAddress call + BitVec.ofNat 64 i - (aeadStack call.cpu).base).toNat :=
    (by decide : 296 ≤ 352).trans (caller_outside_delta _ call.stackExtent _ (cipher_off_stack call capacity i hi))
  have stackA : u.regs.get .rsp = aeadWorkspace call.cpu := retA.stack.trans argsA.sp
  have inputA := input.preserved stackA retA.running heldA keptA ctAway
  have setupC : AbsorbSetup call .ciphertext u :=
    ⟨retA.returns.trans (absorb_ret_pc mode base).1, inputA.live, inputA.stack⟩
  have count : (u.regs.get .r15).toNat = cipherCount call := by
    rw [inputA.registers.2.2.2.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cipher_count_fits call)]
  obtain ⟨argsC, memC⟩ := prepare_ciphertext call setupC inputA.pointer count
  have awayC (i : Nat) (hi : i < cipherCount call) := (far_for_absorb call _ (ctAway i hi)).1
  have stateC : AeadPolyState (byteView (execute aeadDataArgs u).mem) (aeadStatePtr call.cpu) (aeadKeyWords call.cpu block)
      (nativeAbsorb (initWord (aeadKeyWords call.cpu block) 3).toNat (initWord (aeadKeyWords call.cpu block) 4).toNat 0 (messageChunks call.aad.bytes) true) := by
    apply accA.preserved
    intro i hi
    rw [memC]
    exact aead_control_memory_outside _ _ _ _ (aead_control_off_state _ _ hi)
  obtain ⟨v, preC, bodyC, ranC, codeC, retC, _, accC, heldC, frameC, traceC⟩ :=
    absorb_prepared call .ciphertext ranA setupC argsC stateC (cipher_read call capacity) awayC
  change AeadPolyState (byteView v.mem) _ _ (nativeAbsorb _ _ _
    (messageChunks (messageAt (byteView (execute aeadDataArgs u).mem) (ciphertextAddress call) (cipherCount call))) true) at accC
  have msgC : messageAt (byteView (execute aeadDataArgs u).mem) (ciphertextAddress call) (cipherCount call) = ciphertext := by
    rw [← inputA.contents]
    apply messageAt_congr
    intro i hi
    rw [memC]
    apply read8_of_cell
    exact aead_control_memory_outside _ _ _ _ (aead_control_far _ _ (by have := ctAway i hi; omega))
  rw [msgC] at accC
  have keptC (p : Word) (off : 296 ≤ (p - (aeadStack call.cpu).base).toNat) : v.mem.read p = u.mem.read p := by
    refine (frameC p (far_for_absorb call p off).1 (far_for_absorb call p off).2).trans ?_
    exact (congrArg (fun mem : Mem => mem.read p) memC).trans
      (read_of_view_cell (aeadControlMemory u.mem (aeadWorkspace call.cpu) (u.regs.get .r15)) u.mem p
        (aead_control_memory_outside u.mem (aeadWorkspace call.cpu) (u.regs.get .r15) p
          (aead_control_far call.cpu p (by omega))))
  have inputC := inputA.preserved (retC.stack.trans argsC.sp) retC.running heldC keptC ctAway
  have setupL : AbsorbSetup call .lengths v :=
    ⟨retC.returns.trans (absorb_ret_pc mode base).2.1, inputC.live, inputC.stack⟩
  obtain ⟨argsL, memL⟩ := prepare_lengths call setupL inputC.registers.2.2.2.1
  have addressL : lengthsAddress call.cpu = (aeadStack call.cpu).base + 264#64 := by
    rw [lengthsAddress, aead_workspace, BitVec.add_assoc]
    rfl
  have nextL : lengthsAddress call.cpu + 8#64 = (aeadStack call.cpu).base + 272#64 := by
    rw [addressL, BitVec.add_assoc]
    rfl
  have notLength (p : Word) (off : 296 ≤ (p - (aeadStack call.cpu).base).toNat) :
      (byteView (execute aeadLengthsArgs v).mem).cells p = (byteView v.mem).cells p := by
    rw [memL, aead_control_memory_outside _ _ _ _ (aead_control_far _ _ (by omega)),
      byteView_write64, byteView_write64, write64_cells_outside, write64_cells_outside]
    · rw [addressL, copy_offset_distance _ _ 264 (by omega)]; omega
    · rw [nextL, copy_offset_distance _ _ 272 (by omega)]; omega
  have stateL : AeadPolyState (byteView (execute aeadLengthsArgs v).mem) (aeadStatePtr call.cpu) (aeadKeyWords call.cpu block)
      (nativeAbsorb (initWord (aeadKeyWords call.cpu block) 3).toNat (initWord (aeadKeyWords call.cpu block) 4).toNat (nativeAbsorb (initWord (aeadKeyWords call.cpu block) 3).toNat (initWord (aeadKeyWords call.cpu block) 4).toNat 0 (messageChunks call.aad.bytes) true) (messageChunks ciphertext) true) := by
    apply accC.preserved
    intro i hi
    rw [memL, aead_control_memory_outside _ _ _ _ (aead_control_off_state _ _ hi),
      byteView_write64, byteView_write64, write64_cells_outside, write64_cells_outside]
    · rw [aead_state_address, addressL, sub_stack_offset _ 200 i 264 (by omega) (by decide)]; omega
    · rw [aead_state_address, nextL, sub_stack_offset _ 200 i 272 (by omega) (by decide)]; omega
  have readL (i : Nat) (hi : i < 16) : Readable call.authority (lengthsAddress call.cpu + BitVec.ofNat 64 i) := by
    rw [addressL, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.stack_read (264 + i) (by omega)
  have awayL (i : Nat) (hi : i < 16) : 80 ≤
      (lengthsAddress call.cpu + BitVec.ofNat 64 i - aeadAbsorbFloor call.cpu).toNat := by
    rw [addressL, aeadAbsorbFloor, sub_stack_offset _ 264 i 56 (by omega) (by decide)]
    omega
  have counts := (ranC.aad_source call inputC.registers.2.2.2.1).2
  let written := execute aeadLengthsArgs v
  have controlOffLength (i : Nat) (fit : i < 16) :
      16 ≤ (lengthsAddress call.cpu + BitVec.ofNat 64 i - aeadWorkspace call.cpu).toNat := by
    rw [addressL, aead_workspace, sub_stack_offset _ 264 i 136 (by omega) (by decide)]
    omega
  have writtenWords (i : Nat) (fit : i < 2) :
      (byteView written.mem).read64 (lengthsAddress call.cpu + BitVec.ofNat 64 (8 * i)) =
        (byteView ((v.mem.writeSize .q (lengthsAddress call.cpu) (aadCount v)).writeSize .q
          (lengthsAddress call.cpu + 8#64) (v.regs.get .r15))).read64 (lengthsAddress call.cpu + BitVec.ofNat 64 (8 * i)) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show written.mem = (execute aeadLengthsArgs v).mem from rfl, memL]
    exact aead_control_memory_outside _ _ _ _ (controlOffLength _ (by have := j.isLt; omega))
  have lo : (byteView written.mem).read64 (lengthsAddress call.cpu) = BitVec.ofNat 64 call.aad.bytes.size := by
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
    rw [w, byteView_write64, byteView_write64, Crypto.Keccak256.readWord_write_outside _ _ _ _ separate,
      Crypto.Keccak256.readWord_write_same, counts]
  have hi : (byteView written.mem).read64 (lengthsAddress call.cpu + 8#64) = BitVec.ofNat 64 ciphertext.size := by
    rw [show (byteView written.mem).read64 (lengthsAddress call.cpu + 8#64) = _ from writtenWords 1 (by decide),
      byteView_write64, Crypto.Keccak256.readWord_write_same, inputC.registers.2.2.2.2.2, inputC.length]
  have lengthBlock := aead_length_block_bytes (byteView written.mem) (lengthsAddress call.cpu) call.aad.bytes ciphertext
    call.aad_count_fits (by rw [input.length]; exact cipher_count_fits call) lo hi
  obtain ⟨w, preL, bodyL, ranL, codeL, retL, _, accL, heldL, frameL, traceL⟩ :=
    absorb_prepared call .lengths ranC setupL argsL stateL readL awayL
  change AeadPolyState (byteView w.mem) _ _ (nativeAbsorb _ _ _
    (messageChunks (messageAt (byteView written.mem) (lengthsAddress call.cpu) 16)) true) at accL
  rw [lengthBlock] at accL
  have keptL (p : Word) (off : 296 ≤ (p - (aeadStack call.cpu).base).toNat) : w.mem.read p = v.mem.read p :=
    (frameL p (far_for_absorb call p off).1 (far_for_absorb call p off).2).trans
      (read_of_view_cell (execute aeadLengthsArgs v).mem v.mem p (notLength p off))
  refine ⟨w, _, ranL, inputC.preserved (retL.stack.trans argsL.sp) retL.running heldL keptL ctAway,
    retL.returns.trans (absorb_ret_pc mode base).2.2, accL,
    fun p hi => (keptL p hi).trans ((keptC p hi).trans (keptA p hi)),
    ⟨preA, bodyA, preC, bodyC, preL, bodyL, rfl, ⟨?_, traceA⟩, ⟨?_, traceC⟩, ⟨?_, traceL⟩⟩⟩
  · apply FragmentTrace.of_replay codeA ready.pc argsA.live
    rw [absorbArgs, aad_args_accesses _ ready.live, input.registers.2.2.2.1, ready.stack]
    rfl
  · apply FragmentTrace.of_replay codeC setupC.pc argsC.live
    rw [absorbArgs, data_args_accesses _ setupC.live, setupC.stack]
    rfl
  · apply FragmentTrace.of_replay codeL setupL.pc argsL.live
    rw [absorbArgs, lengths_args_accesses _ setupL.live, setupL.stack, inputC.registers.2.2.2.1]
    rfl

end Crypto.Poly1305.X86_64
