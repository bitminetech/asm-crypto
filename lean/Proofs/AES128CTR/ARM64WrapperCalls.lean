import Proofs.AES128CTR.ARM64Wrapper
import Proofs.AES128CTR.ARM64ExpandCall
import Proofs.AES128CTR.ARM64CTRExecution

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded read8_of_cell)
open Crypto.ChaCha20 (atByte atByte_add)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells writeWords_outside writeWords_word)
open Crypto.Reference (AES128Key aes128Expand)

def wrapperStack (s : Arm64.State) : BitVec 64 := savedFrame s - 704#64
def wrapperExpandSite (s : Arm64.State) : Arm64.State := runDecoded expandCallCode (ctrCapacityBranch s)
def wrapperExpanded (s : Arm64.State) : Arm64.State := executeExpandCall (wrapperExpandSite s)
def wrapperHeader (s : Arm64.State) : Arm64.State := runDecoded ctrHeaderCode (wrapperExpanded s)
def wrapperXorSite (s : Arm64.State) : Arm64.State := runDecoded ctrHelperCallCode (wrapperHeader s)

def wrapperSlot (s : Arm64.State) (r : Fin 11) : BitVec 64 := wrapperStack s + BitVec.ofNat 64 (64 * r.val)

structure WrapperCallAccess (s : Arm64.State) : Prop where
  entry : RejectionAccess s
  expand : ExpandCallAccess (wrapperExpandSite s)
  keyOutsideSave : ∀ i : Fin 16, 96 ≤ (atByte (s.readReg64 .x0) i.val - savedFrame s).toNat
  offsetWrite : (wrapperExpanded s).mem.canWrite (headerBase (wrapperExpanded s)) 8 = true
  countWrite : (wrapperExpanded s).mem.canWrite (headerBase (wrapperExpanded s) + 8#64) 8 = true
  sourceRead : (wrapperHeader s).mem.canRead (sourceOffsetAddr (wrapperHeader s)) 8 = true
  keysOutsideHeader : ∀ (r : Fin 11) (i j : Fin 8), 16 ≤
    (atByte (planeAddress (wrapperSlot s r) i) j.val - (s.readReg64 .x3 + 8#64)).toNat

structure OutsideWrapperCalls (s : Arm64.State) (p : BitVec 64) : Prop where
  expandSaved : 96 ≤ (p - savedFrame (wrapperExpandSite s)).toNat
  expandLocal : OutsideRawExpansion (expandCallEntry (wrapperExpandSite s)) p
  schedule : ∀ r : Fin 11, 64 ≤ (p - expandCallSlot (wrapperExpandSite s) r).toNat
  header : 16 ≤ (p - headerBase (wrapperExpanded s)).toNat

theorem expand_setup_keeps (s : Arm64.State) :
    let out := runDecoded expandCallCode s
    out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧
      out.readReg64 .x22 = s.readReg64 .x22 ∧ out.readReg64 .x23 = s.readReg64 .x23 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

attribute [local irreducible] executeExpandCall ctrCapacityBranch wrapperExpanded wrapperHeader wrapperXorSite

set_option maxRecDepth 8192 in
theorem wrapper_call_effect (s : Arm64.State) (key : AES128Key) (access : WrapperCallAccess s)
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec) :
    let out := wrapperXorSite s
    out.readReg64 .x0 = wrapperStack s ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧
    out.readReg64 .x2 = s.readReg64 .x2 + (wrapperHeader s).mem.read64 (s.readReg64 .x2 + 8#64) ∧
    out.readReg64 .x3 = s.readReg64 .x3 + 24#64 ∧ out.readReg64 .x4 = inputCount s ∧
    out.readReg64 .x5 = 0#64 ∧ out.sp = wrapperStack s ∧ out.status = s.status ∧
    out.readReg64 .lr = s.pc + 0x84#64 ∧
    (∀ (r : Fin 11) (b : Fin 4), blockInPlanes (planeFrom out (wrapperSlot s r)) b =
      EthLib.Cryptography.Aes.roundKey (Nr := 10) (aes128Expand key) r.val (by omega)) := by
  let checked := ctrCapacityBranch s
  let call := wrapperExpandSite s
  let expanded := wrapperExpanded s
  let headers := wrapperHeader s
  let out := wrapperXorSite s
  obtain ⟨secret, counter, input, output, count, pc, sp, memory, live⟩ := ctr_accepted_entry_effect s access.entry room
  obtain ⟨keyPointer, slots, _, link, callMem, callSP, callLive⟩ := expand_call_effect checked
  have source : call.readReg64 .x0 = s.readReg64 .x0 := keyPointer.trans secret
  have table : call.readReg64 .x1 = wrapperStack s := slots.trans sp
  have keyBytes (i : Fin 16) : call.mem.read8 (atByte (call.readReg64 .x0) i.val) = key[i].toBitVec := by
    rw [show call.mem = _ from callMem.trans memory, source, ← encoded i]
    exact read8_of_cell _ (writeWords_outside _ _ _ _ _ (access.keyOutsideSave i))
  obtain ⟨keys, returned, afterSP, afterLive, regs, _⟩ := expand_call_ref call key access.expand keyBytes
  have expandedEq : expanded = executeExpandCall call := by unfold expanded wrapperExpanded call; rfl
  rw [← expandedEq] at keys returned afterSP afterLive regs
  obtain ⟨r20, r21, r22, r23⟩ := expand_setup_keeps checked
  have counter' : expanded.readReg64 .x20 = s.readReg64 .x1 := (regs 3).trans (r20.trans counter)
  have input' : expanded.readReg64 .x21 = s.readReg64 .x2 := (regs 4).trans (r21.trans input)
  have output' : expanded.readReg64 .x22 = s.readReg64 .x3 := (regs 5).trans (r22.trans output)
  have count' : expanded.readReg64 .x23 = inputCount s := (regs 6).trans (r23.trans count)
  obtain ⟨headerMem, headerSP, headerLive, headerPC, counter'', input'', output'', count''⟩ :=
    ctr_header_effect expanded access.offsetWrite access.countWrite
  have headersEq : headers = runDecoded ctrHeaderCode expanded := by unfold headers wrapperHeader expanded; rfl
  rw [← headersEq] at headerMem headerSP headerLive headerPC counter'' input'' output'' count''
  obtain ⟨scheduleArg, counterArg, sourceArg, targetArg, countArg, mode, outMem, outSP, outLive, _, outLink⟩ :=
    ctr_helper_call_effect headers access.sourceRead
  have outEq : out = runDecoded ctrHelperCallCode headers := by unfold out wrapperXorSite headers; rfl
  rw [← outEq] at scheduleArg counterArg sourceArg targetArg countArg mode outMem outSP outLive outLink
  have stack : headers.sp = wrapperStack s := headerSP.trans (afterSP.trans (callSP.trans sp))
  refine ⟨scheduleArg.trans stack, counterArg.trans (counter''.trans counter'), ?_, ?_, countArg.trans (count''.trans count'),
    mode, outSP.trans stack, outLive.trans (headerLive.trans (afterLive.trans (callLive.trans live))), ?_, ?_⟩
  · change out.readReg64 .x2 = _
    rw [show out.readReg64 .x2 = _ from sourceArg, sourceOffsetAddr, input'', input']
  · change out.readReg64 .x3 = _
    rw [show out.readReg64 .x3 = _ from targetArg, output'', output']
  · change out.readReg64 .lr = _
    change call.readReg64 .lr = _ at link
    change checked.pc = _ at pc
    rw [show out.readReg64 .lr = _ from outLink, headerPC, returned, link, pc]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · intro r b
    have slot : expandCallSlot call r = wrapperSlot s r := by
      rw [expandCallSlot, table, wrapperSlot, BitVec.shiftLeft_eq_mul_twoPow]
      change wrapperStack s + BitVec.ofNat 64 r.val * BitVec.ofNat 64 64 = _
      rw [← BitVec.ofNat_mul, Nat.mul_comm r.val]
    have data : planeFrom out (wrapperSlot s r) = subWordPlanes expanded (expandCallSlot call r) := by
      rw [slot]
      funext lane
      change out.mem.read64 (planeAddress (wrapperSlot s r) lane) = expanded.mem.read64 (planeAddress (wrapperSlot s r) lane)
      rw [show out.mem = headers.mem from outMem, show headers.mem = outputHeader expanded from headerMem]
      apply read64_eq_of_cells
      intro j
      exact writeWords_outside _ _ _ _ _ (by rw [headerBase, output']; exact access.keysOutsideHeader r lane j)
    exact (congrArg (fun words => blockInPlanes words b) data).trans (keys r b)

theorem wrapper_helper_schedule (s : Arm64.State) (key : AES128Key) (access : WrapperCallAccess s)
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    (entry : CtrXorEntryAccess (wrapperXorSite s)) (r : Fin 11) (b : Fin 4) :
    let ready := ctrXorEntry (wrapperXorSite s)
    blockInPlanes (planeFrom ready (ctrKeySlot ready r)) b =
      EthLib.Cryptography.Aes.roundKey (Nr := 10) (aes128Expand key) r.val (by omega) := by
  let called := wrapperXorSite s
  let ready := ctrXorEntry called
  obtain ⟨pointer, _, _, _, _, _, stack, _, _, keys⟩ := wrapper_call_effect s key access room encoded
  obtain ⟨_, arg, _, _, _, _, memory, _, _, _⟩ := ctr_xor_entry_effect called entry
  have slot : ctrKeySlot ready r = wrapperSlot s r := by
    unfold ctrKeySlot wrapperSlot
    rw [arg, pointer]
  have planes : planeFrom ready (ctrKeySlot ready r) = planeFrom called (wrapperSlot s r) := by
    rw [slot]
    funext lane
    change ready.mem.read64 (planeAddress (wrapperSlot s r) lane) = called.mem.read64 (planeAddress (wrapperSlot s r) lane)
    rw [memory]
    apply read64_eq_of_cells
    intro byte
    apply writeWords_outside
    have round := r.isLt
    have word := lane.isLt
    have octet := byte.isLt
    have outside : 96 ≤ (atByte called.sp (64 * r.val + 8 * lane.val + byte.val) - (called.sp - BitVec.ofNat 64 96)).toNat := by
      rw [stack_distance _ _ _ (by omega)]
      omega
    have addr : atByte (planeAddress (wrapperSlot s r) lane) byte.val =
        atByte called.sp (64 * r.val + 8 * lane.val + byte.val) := by
      rw [← atByte_add, ← atByte_add, stack]
      rfl
    change 96 ≤ (atByte (planeAddress (wrapperSlot s r) lane) byte.val - (called.sp - 96#64)).toNat
    rw [addr]
    exact outside
  exact (congrArg (fun words => blockInPlanes words b) planes).trans (keys r b)

theorem wrapper_setup_frame (s : Arm64.State) (key : AES128Key) (access : WrapperCallAccess s)
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    (p : BitVec 64) (outside : OutsideWrapperCalls s p) :
    (wrapperXorSite s).mem.cells p = (frameMem s 96#64).cells p := by
  let guard := ctrCapacityBranch s
  let expand := wrapperExpandSite s
  let done := wrapperExpanded s
  let headers := wrapperHeader s
  let out := wrapperXorSite s
  obtain ⟨pointer, _, _, _, _, _, _, initialMem, _⟩ := ctr_accepted_entry_effect s access.entry room
  obtain ⟨arg, _, _, _, expandMem, _, _⟩ := expand_call_effect guard
  have initial : expand.mem = frameMem s 96#64 := expandMem.trans initialMem
  have keyArg : expand.readReg64 .x0 = s.readReg64 .x0 := arg.trans pointer
  have memory (i : Fin 16) : expand.mem.read8 (atByte (expand.readReg64 .x0) i.val) = key[i].toBitVec := by
    rw [initial, keyArg, ← encoded i]
    exact read8_of_cell _ (writeWords_outside _ _ _ _ _ (access.keyOutsideSave i))
  have expansion := (expand_call_ref expand key access.expand memory).2.2.2.2.2 p
    outside.expandSaved outside.expandLocal outside.schedule
  have expanded : done = executeExpandCall expand := by unfold done wrapperExpanded expand; rfl
  have prep : headers = runDecoded ctrHeaderCode done := by unfold headers wrapperHeader done; rfl
  have call : out = runDecoded ctrHelperCallCode headers := by unfold out wrapperXorSite headers; rfl
  have outMemory : out.mem = headers.mem := by rw [call]; exact (ctr_helper_call_effect headers access.sourceRead).2.2.2.2.2.2.1
  have headerMemory : headers.mem = outputHeader done := by
    rw [prep]
    exact (ctr_header_effect done access.offsetWrite access.countWrite).1
  change out.mem.cells p = _
  rw [outMemory, headerMemory]
  have cells : (outputHeader done).cells p = done.mem.cells p := writeWords_outside _ _ _ _ _ outside.header
  rw [← expanded] at expansion
  exact cells.trans (expansion.trans (congrArg (fun m : Arm64.Memory => m.cells p) initial))

theorem wrapper_xor_site_memory (s : Arm64.State) (access : WrapperCallAccess s) :
    (wrapperXorSite s).mem = (wrapperHeader s).mem := by
  unfold wrapperXorSite
  exact (ctr_helper_call_effect _ access.sourceRead).2.2.2.2.2.2.1

theorem wrapper_output_headers (s : Arm64.State) (key : AES128Key) (access : WrapperCallAccess s)
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec) :
    let out := wrapperXorSite s
    out.mem.read64 (s.readReg64 .x3 + 8#64) = 24#64 ∧
      out.mem.read64 (s.readReg64 .x3 + 16#64) = inputCount s := by
  let headers := wrapperHeader s
  let expanded := wrapperExpanded s
  have headerEq : headers = runDecoded ctrHeaderCode expanded := by unfold headers wrapperHeader expanded; rfl
  have callEq : wrapperXorSite s = runDecoded ctrHelperCallCode headers := by unfold wrapperXorSite headers; rfl
  obtain ⟨_, _, _, dst, size, _, _, _, _, _⟩ := wrapper_call_effect s key access room encoded
  obtain ⟨mem, _, _, _, _, _, headerDst, headerSize⟩ := ctr_header_effect expanded access.offsetWrite access.countWrite
  rw [← headerEq] at mem headerDst headerSize
  have effect := ctr_helper_call_effect headers access.sourceRead
  have output : expanded.readReg64 .x22 = s.readReg64 .x3 := by
    rw [callEq, effect.2.2.2.1, headerDst] at dst
    exact (BitVec.add_left_inj 24#64).mp dst
  have count : expanded.readReg64 .x23 = inputCount s := by
    rw [callEq, effect.2.2.2.2.1, headerSize] at size
    exact size
  have offsetWord := writeWords_word expanded.mem (headerBase expanded)
    (fun i => if i = 0 then 24#64 else expanded.readReg64 .x23) 2 0 (by decide) (by decide)
  have countWord := writeWords_word expanded.mem (headerBase expanded)
    (fun i => if i = 0 then 24#64 else expanded.readReg64 .x23) 2 1 (by decide) (by decide)
  change (outputHeader expanded).read64 (headerBase expanded + 0#64) = 24#64 at offsetWord
  change (outputHeader expanded).read64 (headerBase expanded + 8#64) = expanded.readReg64 .x23 at countWord
  rw [BitVec.add_zero, headerBase, output] at offsetWord
  rw [headerBase, output, count, BitVec.add_assoc, show 8#64 + 8#64 = 16#64 from rfl] at countWord
  dsimp only
  rw [wrapper_xor_site_memory s access, mem]
  exact ⟨offsetWord, countWord⟩

end Crypto.AES128CTR.ARM64
