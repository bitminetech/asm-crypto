import Proofs.Poly1305.X86MacInit
import Proofs.Poly1305.X86BlocksEqual
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta read8_of_cell write64_cells_outside)
open Crypto.X86_64 (Event DataByte dataAccesses operandAccess byteView byteView_write64 byteView_read byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256 (copy_offset_distance regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (pushedMemory store64_outside savedBase)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Keccak256 (byteLength)

def macFullLength (n : Nat) : Nat := n / 16 * 16

theorem fullLength_mask (n : Word) : n &&& (-16#64) = BitVec.ofNat 64 (macFullLength n.toNat) := by
  have mask : n &&& (-16#64) = n >>> (4 : Nat) <<< (4 : Nat) := by bv_kernel
  rw [mask, ← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, macFullLength]

theorem remainder_mask (n : Word) : (n &&& 15#64).toNat = n.toNat % 16 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod n.toNat 4

def macLow {base : Word} (call : MacInvocation base) : Nat := (initWord (macKeyWords call) 3).toNat
def macHigh {base : Word} (call : MacInvocation base) : Nat := (initWord (macKeyWords call) 4).toNat

theorem length_fits {base : Word} (call : MacInvocation base) : call.message.bytes.size < 2 ^ 64 := by
  have extent := call.messageExtent
  change (call.cpu.regs.get .rsi).toNat + call.message.size ≤ 2 ^ 64 at extent
  obtain ⟨_, _, _, _⟩ := call.layout
  omega

theorem payload_extent {base : Word} (call : MacInvocation base) :
    (macPayloadRegion call.cpu call.message).Valid := by
  apply regionSlice_valid (macMessageRegion call.cpu call.message) _ _ call.messageExtent
  change call.message.offset + call.message.bytes.size ≤ call.message.size
  obtain ⟨_, _, _, _⟩ := call.layout
  omega

theorem payload_away {base : Word} (call : MacInvocation base) (i : Nat) (hi : i < call.message.bytes.size) :
    232 ≤ ((macPayloadRegion call.cpu call.message).base + BitVec.ofNat 64 i - (macStackRegion call.cpu).base).toNat := by
  apply caller_outside_delta _ call.stackExtent
  intro onStack
  apply call.stackMessage _
  refine ⟨onStack, ?_⟩
  change (macMessageRegion call.cpu call.message).Contains (call.cpu.regs.get .rsi +
    BitVec.ofNat 64 call.message.offset + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ call.messageExtent
  change call.message.offset + i < call.message.size
  obtain ⟨_, _, _, _⟩ := call.layout
  omega

theorem mac_initial_frame {base : Word} (call : MacInvocation base) (p : Word)
    (outside : 232 ≤ (p - (macStackRegion call.cpu).base).toNat) :
    (macInitialMemory call).cells p = (byteView call.cpu.mem).cells p := by
  rw [macInitialMemory, initStateMemory_frame, byteView_write64, write64_cells_outside]
  · simp only [byteView, Arm64.Memory.ofFn, mac_frame_outside _ _ outside]
  · rw [mac_link_address, copy_offset_distance _ _ 72 (by omega)]
    omega
  · rw [mac_workspace, copy_offset_distance _ _ 80 (by omega)]
    omega

theorem mac_initial_payload {base : Word} (call : MacInvocation base) :
    messageAt (macInitialMemory call) (macPayloadRegion call.cpu call.message).base call.message.bytes.size = call.message.bytes := by
  have bytes : messageAt (byteView call.cpu.mem) (macPayloadRegion call.cpu call.message).base call.message.bytes.size = call.message.bytes := by
    apply ByteArray.ext
    apply Array.ext
    · exact messageAt_size _ _ _
    · intro i s t
      change (messageAt (byteView call.cpu.mem) (macPayloadRegion call.cpu call.message).base call.message.bytes.size)[i]'s =
        call.message.bytes[i]'t
      rw [messageAt_get]
      change UInt8.ofBitVec ((byteView call.cpu.mem).read8 (call.cpu.regs.get .rsi +
        BitVec.ofNat 64 call.message.offset + BitVec.ofNat 64 i)) = _
      have read := call.encoded.bytes ⟨i, t⟩
      change (byteView call.cpu.mem).read8 (call.cpu.regs.get .rsi + BitVec.ofNat 64 (call.message.offset + i)) = _ at read
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, read, getElem!_pos call.message.bytes i t]
  rw [← bytes]
  simp only [messageAt_size]
  exact messageAt_congr (fun i hi => read8_of_cell _ (mac_initial_frame call _ (payload_away call i hi)))

theorem mac_control_address (s : Cpu) :
    macControl (macWorkspace s) = (macStackRegion s).base + 160#64 := by
  rw [macControl, mac_workspace, BitVec.add_assoc]
  rfl

theorem mac_control_memory_outside (m : Mem) (sp count pad p : Word)
    (apart : 16 ≤ (p - macControl sp).toNat) :
    (byteView (macControlMemory m sp count pad)).cells p = (byteView m).cells p := by
  have next : 8 ≤ (p - (sp + 88#64)).toNat := by
    rw [show sp + 88#64 = macControl sp + 8#64 by simp [macControl, BitVec.add_assoc],
      copy_offset_distance _ _ 8 (by omega)]
    omega
  rw [macControlMemory, byteView_write64, write64_cells_outside _ _ _ _ next, byteView_write64,
    write64_cells_outside _ _ _ _ (by omega)]

theorem mac_control_memory_low (m : Mem) (sp count pad : Word) :
    (macControlMemory m sp count pad).readSize .q (macControl sp) = count := by
  rw [byteView_read64, macControlMemory, byteView_write64]
  trans (m.writeSize .q (macControl sp) count).readSize .q (macControl sp)
  · rw [byteView_read64]
    apply read64_eq_of_cells
    intro i
    apply write64_cells_outside
    rw [macControl, BitVec.add_assoc, Crypto.ARM64.Imported.bv_add_sub_add_left]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have := i.isLt
    omega
  · exact readSize_writeSize_q _ _ _

theorem mac_control_memory_high (m : Mem) (sp count pad : Word) :
    (macControlMemory m sp count pad).readSize .q (macControl sp + 8#64) = pad := by
  rw [show macControl sp + 8#64 = sp + 88#64 by simp [macControl, BitVec.add_assoc], macControlMemory]
  exact readSize_writeSize_q _ _ _

theorem mac_control_word_write {base : Word} (call : MacInvocation base)
    (s : Cpu) (sp : s.regs.get .rsp = macWorkspace call.cpu) (n : Nat) (fit : n + 8 ≤ 232) :
    DataPermitted call.authority (writeWord ((macStackRegion call.cpu).base + BitVec.ofNat 64 n)) := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := hp
  simp only [writeWord, if_true]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact call.stack_write (n + i) (by change i < 8 at hi; omega)

theorem mac_control_args_accesses (s : Cpu) (pad : Word) (live : s.ms = none) :
    dataEvents (macControlArgs pad) s =
      some [writeWord (macControl (s.regs.get .rsp)), writeWord (s.regs.get .rsp + 88#64)] := by
  have saveAcc : localAccesses s (saveWord .rsp 80#64 .rdx 5) = some [writeWord (macControl (s.regs.get .rsp))] := by
    simp [saveWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
      fromReg, Ea.addr, Ea.offset, Size.bytes, writeWord, macControl, BitVec.add_comm]
  have savePad (u : Cpu) : localAccesses u (storeImmediate .rsp 88#64 pad 9) = some [writeWord (u.regs.get .rsp + 88#64)] := by
    simp [storeImmediate, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
      fromReg, Ea.addr, Ea.offset, Size.bytes, writeWord, BitVec.add_comm]
  simp only [macControlArgs, dataEvents, saveAcc, savePad, Option.bind_some, Option.map_some,
    save_word_effect _ _ _ _ _ live, List.nil_append]
  rfl

theorem mac_full_args_data (s : Cpu) (live : s.ms = none) :
    dataEvents macFullArgs s = some [writeWord (macControl (s.regs.get .rsp)), writeWord (s.regs.get .rsp + 88#64)] := by
  let head := macFullArgs.take 4
  have code : macFullArgs = head ++ macControlArgs 1#64 := by decide
  have nilEvents : dataEvents head s = some [] := empty_data _ _ (by decide +kernel)
  let mid := execute head s
  have basics : mid.regs.get .rsp = s.regs.get .rsp ∧ mid.ms = none := by
    have pre : head = [move .rdi .rsp, move .rsi .rbp, move .rdx .r13, roundCount .rdx] := by decide
    simp (config := {decide := true}) [mid, pre, execute, move_effect, round_count_effect, live,
      Cpu.undefBit, Regs.get_set_ne]
  rw [code, dataEvents_append, nilEvents]
  change (dataEvents (macControlArgs 1#64) mid).map ([] ++ ·) = _
  rw [mac_control_args_accesses mid 1#64 basics.2, basics.1]
  rfl

theorem mac_full_args_grants {base : Word} (call : MacInvocation base) (s : Cpu) (live : s.ms = none)
    (sp : s.regs.get .rsp = macWorkspace call.cpu) : DataGrants call.authority macFullArgs s := by
  apply data_grants_of_events (mac_full_args_data s live)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro a found
  rcases found with rfl | rfl
  · rw [sp, mac_control_address]
    exact mac_control_word_write call s sp 160 (by decide)
  · rw [sp, mac_workspace, BitVec.add_assoc]
    exact mac_control_word_write call s sp 168 (by decide)

theorem write_link_preserves {base : Word} (call : MacInvocation base) (label : CallLabel) (s : Cpu)
    (stack : s.regs.get .rsp = macWorkspace call.cpu) (p : Word)
    (dist : 8 ≤ (p - ((macStackRegion call.cpu).base + 72#64)).toNat) :
    (byteView (enteredCall base label s).mem).cells p = (byteView s.mem).cells p := by
  change (byteView (s.mem.writeSize .q (s.regs.get .rsp - 8#64) _)).cells p = _
  rw [byteView_write64, write64_cells_outside]
  rw [stack, mac_link_address]
  exact dist

theorem entered_mac_floor {base : Word} (call : MacInvocation base) (label : CallLabel) (s : Cpu)
    (sp : s.regs.get .rsp = macWorkspace call.cpu) :
    stackFloor (enteredCall base label s) = (macStackRegion call.cpu).base := by
  have link : (enteredCall base label s).regs.get .rsp = s.regs.get .rsp - 8#64 := by simp [enteredCall]
  rw [stackFloor, link, sp, mac_link_address, BitVec.add_sub_cancel]

structure MacFullResult (base : Word) (call : MacInvocation base) (out : Cpu) : Prop where
  pc : out.rip = resume base .macFull
  live : out.ms = none
  stack : out.regs.get .rsp = macWorkspace call.cpu
  target : out.regs.get .r12 = (macTagRegion call.cpu).base
  source : out.regs.get .rbp = (macPayloadRegion call.cpu call.message).base
  count : out.regs.get .r13 = BitVec.ofNat 64 call.message.bytes.size
  accumulator : stateAccumulator (byteView out.mem) (macWorkspace call.cpu) = nativeAbsorb (macLow call) (macHigh call) 0
    (messageChunks (call.message.bytes.extract 0 (macFullLength call.message.bytes.size))) true
  reduced : stateAccumulator (byteView out.mem) (macWorkspace call.cpu) < 4 * radix ^ 2 + radix
  frame : ∀ p, 80 ≤ (p - (macStackRegion call.cpu).base).toNat → 24 ≤ (p - macWorkspace call.cpu).toNat →
    16 ≤ (p - macControl (macWorkspace call.cpu)).toNat →
    (byteView out.mem).cells p = (macInitialMemory call).cells p

structure MacBlocksTrace {base : Word} (call : MacInvocation base) (label : CallLabel)
    (pad : Bool) (src : Word) (count : Nat) (events : List Event) : Prop where
  trace : ∃ ready, let s := enteredCall base label ready
    ready.rip = callPC base label ∧ ready.regs.get .rsp = macWorkspace call.cpu ∧
    s.regs.get .rdi = macWorkspace call.cpu ∧ s.regs.get .rsi = src ∧ s.regs.get .rdx = macControl (macWorkspace call.cpu) ∧ inputCount s = count ∧
    events = callTrace label ready ++ events.tail ∧
    BlocksEntry s pad ∧ BlocksReplay (routineAddress base .absorb) call.authority s (blocksPath (inputCount s))
      events.tail (execute (blocksPath (inputCount s)) s)

structure MacFullTrace {base : Word} (call : MacInvocation base) (events : List Event) : Prop where
  trace : ∃ s first last,
    events = first ++ observations macFullArgs s ++ last ∧ MacInitTrace call first ∧
    s.rip = resume base .macInit ∧ s.ms = none ∧ s.regs.get .rsp = macWorkspace call.cpu ∧
    MacBlocksTrace call .macFull true (macPayloadRegion call.cpu call.message).base
      (macFullLength call.message.bytes.size) last

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9500000 in
theorem mac_absorb_full {base : Word} (call : MacInvocation base) :
    ∃ out events, LinkedReplay macRoutines base call.authority call.cpu events out ∧
      events.length ≤ 74 + 160 * macFullLength call.message.bytes.size ∧ MacFullResult base call out ∧ MacFullTrace call events := by
  obtain ⟨s, first, prior, firstLen, facts, initTrace⟩ := mac_initialize call
  let ready := execute macFullArgs s
  let label := CallLabel.macFull
  let entered := enteredCall base label ready
  have member : CallRoutine.authenticate ∈ macRoutines := by simp [macRoutines]
  have callee : CallRoutine.absorb ∈ macRoutines := by simp [macRoutines]
  have addr : s.rip = routineAddress base .authenticate + 0x2a#64 := by
    rw [facts.pc, resume, callPC, BitVec.add_assoc]
    rfl
  obtain ⟨mem, pc, live, sp, a0, a1, a2, bp, count, tag⟩ := mac_full_args_effect s facts.live
  obtain ⟨setup, prep, fragment⟩ := prior.fragment member mac_fragments_checked.2.1 addr
    (call.code _ member) (call.codeGrants _ member) (mac_full_args_grants call s facts.live facts.stack) live
  have atCall : ready.rip = callPC base label := by
    rw [pc, addr, BitVec.add_assoc]
    rfl
  have stack := sp.trans facts.stack
  have site := prep.callReady label atCall live call.code call.codeGrants member callee (call.linkWrite stack)
  have h0 : entered.regs.get .rdi = macWorkspace call.cpu := (enteredCall_reg _ _ _ _ (by decide)).trans (a0.trans facts.stack)
  have h1 : entered.regs.get .rsi = (macPayloadRegion call.cpu call.message).base :=
    (enteredCall_reg _ _ _ _ (by decide)).trans (a1.trans facts.source)
  have control : entered.regs.get .rdx = macControl (macWorkspace call.cpu) :=
    (enteredCall_reg _ _ _ _ (by decide)).trans (a2.trans (congrArg macControl facts.stack))
  have before (p : Word) (away : 8 ≤ (p - ((macStackRegion call.cpu).base + 72#64)).toNat) :=
    write_link_preserves call label ready stack p away
  have ctrlBefore (i : Nat) (hi : i < 16) :
    (byteView entered.mem).cells (entered.regs.get .rdx + BitVec.ofNat 64 i) =
      (byteView ready.mem).cells (entered.regs.get .rdx + BitVec.ofNat 64 i) := by
    apply before
    rw [control, mac_control_address, BitVec.add_assoc, ← BitVec.ofNat_add,
      copy_offset_distance _ _ 72 (by rw [address_delta]; simp; omega), address_delta]
    simp
    omega
  have low : blocksCountWord entered = s.regs.get .r13 &&& (-16#64) := by
    unfold blocksCountWord
    rw [byteView_read64]
    trans ready.mem.readSize .q (entered.regs.get .rdx)
    · rw [byteView_read64]
      apply read64_eq_of_cells
      intro i
      exact ctrlBefore i.val (by have := i.isLt; omega)
    · rw [control, ← facts.stack, mem, mac_control_memory_low]
  have h2 : inputCount entered = macFullLength call.message.bytes.size := by
    rw [inputCount, low, fullLength_mask, facts.count]
    have fit : macFullLength call.message.bytes.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) (length_fits call)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (length_fits call), Nat.mod_eq_of_lt fit]
  have h3 : blocksPadWord entered = 1#64 := by
    unfold blocksPadWord
    rw [byteView_read64]
    trans ready.mem.readSize .q (entered.regs.get .rdx + 8#64)
    · rw [byteView_read64]
      apply read64_eq_of_cells
      intro i
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ctrlBefore (8 + i.val) (by have := i.isLt; omega)
    · rw [control, ← facts.stack, mem, mac_control_memory_high]
  have floor : stackFloor entered = (macStackRegion call.cpu).base := entered_mac_floor call label ready stack
  have keep (p : Word) (outside : 80 ≤ (p - (macStackRegion call.cpu).base).toNat)
      (apart : 16 ≤ (p - macControl (macWorkspace call.cpu)).toNat) :
      (byteView entered.mem).cells p = (macInitialMemory call).cells p := by
    rw [before p (by rw [copy_offset_distance _ _ 72 (by omega)]; omega), mem, mac_control_memory_outside, facts.memory]
    rwa [facts.stack]
  have words (i : Nat) (hi : i < 8) : limb entered i = initWord (macKeyWords call) i := by
    rw [limb, byteView_read64, h0, ← initStateMemory_limb _ _ _ i hi]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply keep
    swap
    · rw [macControl, ← BitVec.sub_sub, address_delta, BitVec.toNat_sub, BitVec.toNat_ofNat]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      have := j.isLt
      omega
    rw [mac_workspace, BitVec.add_assoc, address_delta]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have := j.isLt
    omega
  have zero : stateAccumulator (byteView entered.mem) (entered.regs.get .rdi) = 0 := by
    rw [stateAccumulator,
      show (byteView entered.mem).read64 (entered.regs.get .rdi) = 0#64 by simpa [limb, byteView_read64, initWord] using words 0 (by decide),
      show (byteView entered.mem).read64 (entered.regs.get .rdi + 8#64) = 0#64 by simpa [limb, byteView_read64, initWord] using words 1 (by decide),
      show (byteView entered.mem).read64 (entered.regs.get .rdi + 16#64) = 0#64 by simpa [limb, byteView_read64, initWord] using words 2 (by decide)]
    rfl
  have code := call.codeGrants _ callee
  have entry : BlocksEntry entered true := by
    refine ⟨live, ?_, ?_, ?_, ?_, ?_, ?_, h3, by rw [zero]; decide, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have n : byteLength blocksInstructions = blocksSize := by decide +kernel
      exact (code.code i (by simpa only [routineInstructions, n] using hi)).1
    · rw [enteredCall_return]
      exact site.canonicalResume
    · intro i hi
      rw [h0, floor, mac_workspace, BitVec.add_assoc, address_delta]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    · intro i hi
      rw [h2] at hi
      rw [h1, floor]
      exact (by decide : 72 ≤ 232).trans (payload_away call i (hi.trans_le (Nat.div_mul_le_self _ _)))
    · intro i hi
      rw [savedBase_offset, floor, h0, mac_workspace, BitVec.add_assoc, Crypto.ARM64.Imported.bv_add_sub_add_left]
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    · intro i hi
      rw [control, floor, mac_control_address, BitVec.add_assoc, ← BitVec.ofNat_add, address_delta]
      simp
      omega
    · rw [words 3 (by decide)]; exact clampLow_lt _
    · rw [words 4 (by decide)]; exact clampHigh_lt _
    · rw [words 4 (by decide)]; exact clampHigh_divisible _
    · rw [words 5 (by decide), words 4 (by decide)]; exact clampHigh_scaled _
  have rights : BlocksAuthority call.authority entered := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [floor]
      exact call.stack_read i (by omega)
    · intro i hi
      rw [floor]
      exact call.stack_write i (by omega)
    · intro i hi
      rw [control, mac_control_address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (160 + i) (by omega)
    · intro i hi
      rw [h2] at hi
      rw [h1]
      exact call.payloadRead _ (caller_region_contains_offset _ (payload_extent call) i
        (hi.trans_le (Nat.div_mul_le_self _ _)))
    · intro i hi
      rw [h0, mac_workspace, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (80 + i) (by omega)
    · intro i hi
      rw [h0, mac_workspace, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_write (80 + i) (by omega)
  obtain ⟨last, run, result, body⟩ := blocks_call label ready site rfl member callee true entry code rights
  let out := execute (blocksPath (inputCount entered)) entered
  have src : messageAt (byteView entered.mem) (entered.regs.get .rsi) (inputCount entered) =
      call.message.bytes.extract 0 (macFullLength call.message.bytes.size) := by
    rw [h1, h2, ← mac_initial_payload call, messageAt_extract,
      messageAt_size, Nat.min_eq_left (show macFullLength call.message.bytes.size ≤ call.message.bytes.size from Nat.div_mul_le_self _ _),
      Nat.sub_zero, BitVec.add_zero]
    apply messageAt_congr
    intro i hi
    have away := payload_away call i (hi.trans_le (Nat.div_mul_le_self _ _))
    apply read8_of_cell
    apply keep _ (by omega)
    rw [mac_control_address, copy_offset_distance _ _ 160 (by omega)]
    omega
  have value := result.exactAccumulator
  change stateAccumulator (byteView out.mem) (entered.regs.get .rdi) = _ at value
  rw [src, zero, h0, words 3 (by decide), words 4 (by decide)] at value
  refine ⟨out, first ++ setup ++ last, prep.append run.replay, ?_, ⟨run.returns, run.running, run.stack.trans stack,
    (run.saved ⟨2, by decide⟩).trans (tag.trans facts.target), (run.saved ⟨1, by decide⟩).trans (bp.trans facts.source),
    (run.saved ⟨3, by decide⟩).trans (count.trans facts.count), value, ?_, ?_⟩,
    ⟨s, first, last, by rw [fragment.observations_eq], initTrace, facts.pc, facts.live, facts.stack,
      ⟨ready, atCall, stack, h0, h1, control, h2, run.observation, entry, body⟩⟩⟩
  · rw [List.length_append, List.length_append, firstLen, fragment.event_count]
    have bound := body.event_count.trans_le (blocks_path_length entered)
    change last.tail.length ≤ 160 * inputCount entered + 30 at bound
    rw [h2] at bound
    have steps : macFullArgs.length = 7 := by decide
    rw [steps]
    cases last <;> simp only [List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] at bound ⊢ <;> omega
  · rw [← h0]
    exact result.reduced
  · intro p a b c
    have same := result.frame p (by rw [floor]; omega) (by rwa [h0])
    exact (congrArg (fun byte => some (none, byte)) same).trans (keep p a c)

end Crypto.Poly1305.X86_64
