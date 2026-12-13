import Proofs.Poly1305.X86AeadLinked

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64 (DataByte Event byteView byteView_read64 byteView_read)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_outside frame_saved_memory savedBase)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem AeadInvocation.read_count {base mode} (call : AeadInvocation base mode) (i : Nat) (hi : i < 8) :
    Readable call.authority (call.cpu.regs.get .rdx + 16#64 + BitVec.ofNat 64 i) := by
  let r := aeadHeader (call.cpu.regs.get .rdx)
  have layout := call.textLayout
  have valid := call.extent (aeadText call.cpu call.text) (by simp [aeadInputs])
  have extent : r.Valid := by
    change (call.cpu.regs.get .rdx).toNat + call.text.size ≤ 2 ^ 64 at valid
    change (call.cpu.regs.get .rdx).toNat + 24 ≤ 2 ^ 64
    obtain ⟨_, _, _, _⟩ := layout
    omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact call.inputRead r (by simp [r, aeadReads]) _
    (caller_region_contains_offset r extent (16 + i) (by change 16 + i < 24; omega))

theorem AeadInvocation.read_capacity {base mode} (call : AeadInvocation base mode) (i : Nat) (hi : i < 8) :
    Readable call.authority (call.cpu.regs.get .r8 + BitVec.ofNat 64 i) := by
  have valid := call.outputExtent
  change (call.cpu.regs.get .r8).toNat + call.capacity ≤ 2 ^ 64 at valid
  let r : Region := ⟨call.cpu.regs.get .r8, 8⟩
  have extent : r.Valid := by change (call.cpu.regs.get .r8).toNat + 8 ≤ 2 ^ 64; have := call.capacityHeader; omega
  exact call.capacityRead _ (caller_region_contains_offset r extent i hi)

theorem frame_memory_read {base mode} (call : AeadInvocation base mode) (p : Word)
    (apart : ∀ i : Fin 8, ¬(aeadStack call.cpu).Contains (p + BitVec.ofNat 64 i.val)) :
    (pushedMemory call.cpu 6).readSize .q p = call.cpu.mem.readSize .q p := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro i
  have outside := caller_outside_delta _ call.stackExtent _ (apart i)
  change 352 ≤ _ at outside
  have saved : 48 ≤ (p + BitVec.ofNat 64 i.val - savedBase call.cpu).toNat := by
    rw [aead_saved, Crypto.HMACSHA256.copy_offset_distance _ _ 304 (by omega)]
    omega
  have bytes := frame_saved_outside .entry call.cpu (p + BitVec.ofNat 64 i.val) saved
  rw [frame_saved_memory] at bytes
  exact congrArg (fun x => some (none, x)) bytes

theorem AeadStart.read_public {base mode} (call : AeadInvocation base mode) {s} (ready : AeadStart call s) :
    textLength s = BitVec.ofNat 64 call.text.bytes.size ∧ outputCapacity s = BitVec.ofNat 64 call.capacity := by
  have apart : ∀ i : Fin 8, ¬(aeadStack call.cpu).Contains (call.cpu.regs.get .rdx + 16#64 + BitVec.ofNat 64 i.val) := by
    intro i hit
    have mem : aeadText call.cpu call.text ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
    have inside := caller_region_contains_offset _ (call.extent _ mem) (16 + i.val)
      (by change 16 + i.val < call.text.size; have := i.isLt; obtain ⟨_, _, _, _⟩ := call.textLayout; omega)
    change (aeadText call.cpu call.text).Contains (call.cpu.regs.get .rdx + BitVec.ofNat 64 (16 + i.val)) at inside
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at inside
    exact call.stackInputs _ mem _ ⟨hit, inside⟩
  have away : ∀ i : Fin 8, ¬(aeadStack call.cpu).Contains (call.cpu.regs.get .r8 + BitVec.ofNat 64 i.val) := by
    intro i hit
    exact call.stackOutput _ ⟨hit, caller_region_contains_offset _ call.outputExtent i.val
      (i.isLt.trans_le call.capacityHeader)⟩
  constructor
  · rw [textLength, ready.text, ready.memory]
    change (pushedMemory call.cpu 6).readSize .q (call.cpu.regs.get .rdx + 16#64) = _
    rw [frame_memory_read call _ apart, byteView_read64]
    exact call.textEncoding.count
  · rw [outputCapacity, ready.output, ready.memory]
    change (pushedMemory call.cpu 6).readSize .q (call.cpu.regs.get .r8) = _
    rw [frame_memory_read call _ away]
    exact call.capacityEncoding

theorem text_count_fits {base mode} (call : AeadInvocation base mode) : call.text.bytes.size < 2 ^ 64 := by
  have valid := call.extent (aeadText call.cpu call.text) (by simp [aeadInputs])
  change (call.cpu.regs.get .rdx).toNat + call.text.size ≤ 2 ^ 64 at valid
  obtain ⟨_, _, _, _⟩ := call.textLayout
  omega

theorem gate_destination {base mode} (call : AeadInvocation base mode) (off : Nat)
    (fits : off < Crypto.Keccak256.byteLength (routineInstructions (aeadRoutine mode))) :
    canonical (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 off) = true :=
  ((call.codeGrants _ (by simp [aeadRoutines])).code off fits).1

private theorem gates_mem_rights (a : Authority) (s : Cpu) (p : Word) (offset : Word)
    (safe : ∀ i < 8, Readable a (p + offset + BitVec.ofNat 64 i)) :
    DataPermitted a (readWord (p + offset)) := by
  intro addr owned
  obtain ⟨i, hi, rfl⟩ := owned
  exact safe i hi

private theorem count_observation (s : Cpu) :
    localAccesses s textCountLoad = some [readWord (s.regs.get .r12 + 16#64)] := by
  simp [textCountLoad, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, readWord, fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

private theorem cap_observation (s : Cpu) :
    localAccesses s outputCapacityLoad = some [readWord (s.regs.get .r14)] := by
  simp [outputCapacityLoad, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, readWord, fromReg, Ea.addr, Ea.offset]

private theorem status_effect (s : Cpu) (value : Word) (fits : Value.trunc .d value = value) (live : s.ms = none) :
    step (statusMove value) s = {s with regs := s.regs.set .rax value, rip := s.rip + 5#64} :=
  immediate_effect s .rax value fits live

private theorem count_effect (s : Cpu) (live : s.ms = none) :
    step textCountLoad s = {s with regs := s.regs.set .r15 (textLength s), rip := s.rip + 5#64} :=
  load_word_effect s .r15 .r12 16#64 5 live

private theorem seal_gate_data {base} (call : AeadInvocation base .seal) {s} (ready : AeadStart call s) :
    dataEvents sealCapacity s = some [readWord (call.cpu.regs.get .rdx + 16#64), readWord (call.cpu.regs.get .r8)] := by
  have firstLive : (step (statusMove 1#64) s).ms = none := by
    rw [status_effect _ _ (by decide) ready.live]
    exact ready.live
  have txt : (step (statusMove 1#64) s).regs.get .r12 = call.cpu.regs.get .rdx := by
    rw [status_effect _ _ (by decide) ready.live]
    exact (Regs.get_set_ne _ _ _ _ (by decide)).trans ready.text
  have dst : (step textCountLoad (step (statusMove 1#64) s)).regs.get .r14 = call.cpu.regs.get .r8 := by
    rw [count_effect _ firstLive, status_effect _ _ (by decide) ready.live]
    exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.r15 ≠ .r14)).trans
      ((Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r14)).trans ready.output)
  simp only [sealCapacity, dataEvents, count_observation, cap_observation, txt, dst]
  rfl

private theorem open_length_data {base} (call : AeadInvocation base .openPacket) {s} (ready : AeadStart call s) :
    dataEvents openTagLength s = some [readWord (call.cpu.regs.get .rdx + 16#64)] := by
  have txt : (step (statusMove 6#64) s).regs.get .r12 = call.cpu.regs.get .rdx := by
    rw [status_effect _ _ (by decide) ready.live]
    exact (Regs.get_set_ne _ _ _ _ (by decide)).trans ready.text
  simp only [openTagLength, dataEvents, count_observation, txt]
  rfl

private theorem open_room_data {base} (call : AeadInvocation base .openPacket) (s : Cpu)
    (live : s.ms = none) (output : s.regs.get .r14 = call.cpu.regs.get .r8) :
    dataEvents openCapacity s = some [readWord (call.cpu.regs.get .r8)] := by
  have dst : (step (statusMove 1#64) s).regs.get .r14 = call.cpu.regs.get .r8 := by
    rw [status_effect _ _ (by decide) live]
    exact (Regs.get_set_ne _ _ _ _ (by decide)).trans output
  simp only [openCapacity, dataEvents, cap_observation, dst]
  rfl

structure SealGateTrace {base} (call : AeadInvocation base .seal) (events : List Event) : Prop where
  parts : ∃ entry cap cmp, events = entry ++ cap ++ cmp ∧ EntryTrace call entry ∧
    FragmentTrace sealCapacity (routineAddress base .seal + 0x20#64)
      [readWord (call.cpu.regs.get .rdx + 16#64), readWord (call.cpu.regs.get .r8)] cap ∧
    if call.capacity < 40 then cmp = [] else
      FragmentTrace (capacityAgainstCount 0x143#64) (routineAddress base .seal + 0x37#64) [] cmp

structure OpenGateTrace {base} (call : AeadInvocation base .openPacket) (events : List Event) : Prop where
  parts : ∃ entry count cap cmp, events = entry ++ count ++ cap ++ cmp ∧ EntryTrace call entry ∧
    FragmentTrace openTagLength (routineAddress base .openPacket + 0x20#64)
      [readWord (call.cpu.regs.get .rdx + 16#64)] count ∧
    if call.text.bytes.size < 16 then cap = [] ∧ cmp = [] else
      FragmentTrace openCapacity (routineAddress base .openPacket + 0x34#64) [readWord (call.cpu.regs.get .r8)] cap ∧
      if call.capacity < 24 then cmp = [] else
        FragmentTrace (capacityAgainstCount 0x153#64) (routineAddress base .openPacket + 0x46#64) [] cmp

private theorem seal_gate_grants {base} (call : AeadInvocation base .seal) {s} (ready : AeadStart call s) :
    DataGrants call.authority sealCapacity s := by
  let first := step (statusMove 1#64) s
  let second := step textCountLoad first
  have text : first.regs.get .r12 = call.cpu.regs.get .rdx := by
    rw [show first = _ from status_effect s 1#64 (by decide) ready.live]
    exact (Regs.get_set_ne _ _ _ _ (by decide)).trans ready.text
  have live : first.ms = none := by
    rw [show first = _ from status_effect s 1#64 (by decide) ready.live]
    exact ready.live
  have out : second.regs.get .r14 = call.cpu.regs.get .r8 := by
    rw [show second = _ from count_effect first live, show first = _ from status_effect s 1#64 (by decide) ready.live]
    exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.r15 ≠ .r14)).trans
      ((Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r14)).trans ready.output)
  refine ⟨⟨[], rfl, by simp⟩, ⟨_, count_observation first, ?_⟩, ⟨_, cap_observation second, ?_⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · intro a member
    obtain rfl := List.mem_singleton.mp member
    rw [text]
    exact gates_mem_rights _ s _ _ call.read_count
  · intro a member p inside
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨j, hi, rfl⟩ := inside
    rw [out]
    exact call.read_capacity j hi

private theorem compare_grants (a : Authority) (s : Cpu) (d : Word) : DataGrants a (capacityAgainstCount d) s := by
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem seal_gate_path {base} (call : AeadInvocation base .seal) :
    ∃ out events, LinkedReplay (aeadRoutines .seal) base call.authority call.cpu events out ∧
      events.length ≤ 19 ∧ out.rip = routineAddress base .seal +
        (if call.capacity < 40 + call.text.bytes.size then 0x183#64 else 0x40#64) ∧
      out.regs.get .r15 = BitVec.ofNat 64 call.text.bytes.size ∧ out.regs.get .rax = 1#64 ∧
      out.ms = none ∧ out.mem = pushedMemory call.cpu 6 ∧ out.regs.get .rsp = aeadWorkspace call.cpu ∧
      out.regs.get .rbx = (aeadKey call.cpu).base ∧ out.regs.get .rbp = (aeadNonce call.cpu).base ∧
      out.regs.get .r12 = (aeadText call.cpu call.text).base ∧ out.regs.get .r13 = (aeadAad call.cpu call.aad).base ∧
      out.regs.get .r14 = (aeadOutput call.cpu call.capacity).base ∧ SealGateTrace call events := by
  obtain ⟨s, first, prior, firstCost, input, enter⟩ := aead_start call
  let mid := execute sealCapacity s
  have member : CallRoutine.seal ∈ aeadRoutines .seal := by simp [aeadRoutines, aeadRoutine]
  have target : canonical (s.rip + 355#64) = true := by
    rw [input.pc, BitVec.add_assoc]
    exact gate_destination call 0x183 (by decide +kernel)
  obtain ⟨pc, registers, memory, running⟩ := seal_capacity_effect s input.live target
  obtain ⟨text, cap⟩ := input.read_public call
  have capNat : (outputCapacity s).toNat = call.capacity := by
    rw [cap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.capacityFits]
  have textNat : (textLength s).toNat = call.text.bytes.size := by
    rw [text, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (text_count_fits call)]
  have same (r : GPR) (hx : .rax ≠ r) (hy : .r15 ≠ r) (hz : .rcx ≠ r) : mid.regs.get r = s.regs.get r := by
    change (execute sealCapacity s).regs.get r = _
    rw [registers, Regs.get_set_ne _ _ _ _ hz, Regs.get_set_ne _ _ _ _ hy, Regs.get_set_ne _ _ _ _ hx]
  have count : mid.regs.get .r15 = BitVec.ofNat 64 call.text.bytes.size := by
    change (execute sealCapacity s).regs.get .r15 = _
    rw [registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .r15), Regs.get_set_same, text]
  have status : mid.regs.get .rax = 1#64 := by
    change (execute sealCapacity s).regs.get .rax = _
    rw [registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rax),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.r15 ≠ .rax), Regs.get_set_same]
  obtain ⟨middle, check, capacityReplay⟩ := prior.fragment member gates_checked.1 input.pc
    (call.code _ member) (call.codeGrants _ member) (seal_gate_grants call input) running
  have tested := FragmentTrace.of_replay capacityReplay input.pc running (seal_gate_data call input)
  rw [capNat] at pc
  have prefixCost : (first ++ middle).length = 17 := by rw [List.length_append, firstCost, capacityReplay.event_count]; decide
  by_cases fail : call.capacity < 40
  · have small : call.capacity < 40 + call.text.bytes.size := by omega
    have endPC : mid.rip = routineAddress base .seal + 0x183#64 := by rw [pc, if_pos fail, input.pc, BitVec.add_assoc]; rfl
    exact ⟨mid, _, check, prefixCost.trans_le (by decide), if_pos small ▸ endPC, count, status,
      running, memory.trans input.memory, (same _ (by decide) (by decide) (by decide)).trans input.stack,
      (same _ (by decide) (by decide) (by decide)).trans input.key, (same _ (by decide) (by decide) (by decide)).trans input.nonce,
      (same _ (by decide) (by decide) (by decide)).trans input.text, (same _ (by decide) (by decide) (by decide)).trans input.aad,
      (same _ (by decide) (by decide) (by decide)).trans input.output,
      ⟨first, middle, [], by simp, enter, tested, if_pos fail ▸ rfl⟩⟩
  have comparePC : mid.rip = routineAddress base .seal + 0x37#64 := by rw [pc, if_neg fail, input.pc, BitVec.add_assoc]; rfl
  have branch : canonical (mid.rip + (9#64 + 0x143#64)) = true := by
    rw [comparePC, BitVec.add_assoc]
    exact gate_destination call 0x183 (by decide +kernel)
  have avail : (mid.regs.get .rcx).toNat = call.capacity - 40 := by
    change ((execute sealCapacity s).regs.get .rcx).toNat = _
    rw [registers, Regs.get_set_same, word_difference_of_fit, capNat]
    · rfl
    · rw [capNat]
      exact Nat.le_of_not_lt fail
  have length : (mid.regs.get .r15).toNat = call.text.bytes.size := by
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (text_count_fits call)]
  have decision : call.capacity - 40 < call.text.bytes.size ↔ call.capacity < 40 + call.text.bytes.size := by omega
  obtain ⟨p, gpr, mem, live⟩ := capacity_against_count_effect mid 0x143#64 running branch
  simp only [avail, length, decision] at p
  let out := execute (capacityAgainstCount 0x143#64) mid
  obtain ⟨last, run, compared⟩ := check.fragment member gates_checked.2.1 comparePC
    (call.code _ member) (call.codeGrants _ member) (compare_grants _ _ _) live
  have finished : out.rip = routineAddress base .seal +
      (if call.capacity < 40 + call.text.bytes.size then 0x183#64 else 0x40#64) := by
    rw [p, comparePC]
    split <;> rw [BitVec.add_assoc] <;> rfl
  refine ⟨out, _, run, ?_, finished, ?_, ?_, live, mem.trans (memory.trans input.memory), ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨first, middle, last, rfl, enter, tested, if_neg fail ▸ FragmentTrace.of_replay compared comparePC live rfl⟩⟩
  · rw [List.length_append, prefixCost, compared.event_count]
    decide
  all_goals
    change (execute (capacityAgainstCount 0x143#64) mid).regs.get _ = _
    rw [gpr]
  all_goals
    first
    | exact count
    | exact status
    | rw [same _ (by decide) (by decide) (by decide)]
      first | exact input.stack | exact input.key | exact input.nonce | exact input.text | exact input.aad | exact input.output

def openGateStatus (n capacity : Nat) : Option Nat :=
  if n < 16 then some 6 else if capacity < 24 + (n - 16) then some 1 else none

structure OpenGateState {base} (call : AeadInvocation base .openPacket) (s : Cpu) : Prop where
  pc : s.rip = routineAddress base .openPacket +
    (if (openGateStatus call.text.bytes.size call.capacity).isSome then 0x1a2#64 else 0x4f#64)
  status : ∀ code, openGateStatus call.text.bytes.size call.capacity = some code → s.regs.get .rax = BitVec.ofNat 64 code
  count : openGateStatus call.text.bytes.size call.capacity = none → s.regs.get .r15 = BitVec.ofNat 64 (call.text.bytes.size - 16)
  live : s.ms = none
  memory : s.mem = pushedMemory call.cpu 6
  stack : s.regs.get .rsp = aeadWorkspace call.cpu
  key : s.regs.get .rbx = (aeadKey call.cpu).base
  nonce : s.regs.get .rbp = (aeadNonce call.cpu).base
  text : s.regs.get .r12 = (aeadText call.cpu call.text).base
  aad : s.regs.get .r13 = (aeadAad call.cpu call.aad).base
  output : s.regs.get .r14 = (aeadOutput call.cpu call.capacity).base

private theorem open_tag_grants {base} (call : AeadInvocation base .openPacket) {s} (ready : AeadStart call s) :
    DataGrants call.authority openTagLength s := by
  let first := step (statusMove 6#64) s
  have txt : first.regs.get .r12 = call.cpu.regs.get .rdx := by
    rw [show first = _ from status_effect s 6#64 (by decide) ready.live]
    exact (Regs.get_set_ne _ _ _ _ (by decide)).trans ready.text
  refine ⟨⟨[], rfl, by simp⟩, ⟨_, count_observation first, ?_⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  intro access member
  obtain rfl := List.mem_singleton.mp member
  rw [txt]
  exact gates_mem_rights _ s _ _ call.read_count

private theorem open_capacity_grants {base} (call : AeadInvocation base .openPacket) (s : Cpu)
    (live : s.ms = none) (output : s.regs.get .r14 = call.cpu.regs.get .r8) :
    DataGrants call.authority openCapacity s := by
  let first := step (statusMove 1#64) s
  have dst : first.regs.get .r14 = call.cpu.regs.get .r8 := by
    rw [show first = _ from status_effect s 1#64 (by decide) live]
    exact (Regs.get_set_ne _ _ _ _ (by decide)).trans output
  refine ⟨⟨[], rfl, by simp⟩, ⟨_, cap_observation first, ?_⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  intro access member p hit
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨i, hi, rfl⟩ := hit
  rw [dst]
  exact call.read_capacity i hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 11500000 in
theorem open_gate_path {base} (call : AeadInvocation base .openPacket) :
    ∃ out events, LinkedReplay (aeadRoutines .openPacket) base call.authority call.cpu events out ∧
      events.length ≤ 22 ∧ OpenGateState call out ∧ OpenGateTrace call events := by
  obtain ⟨s, first, prior, firstCost, input, enter⟩ := aead_start call
  have active : CallRoutine.openPacket ∈ aeadRoutines .openPacket := by simp [aeadRoutines, aeadRoutine]
  have image := call.code _ active
  have code := call.codeGrants _ active
  have exitCanonical := gate_destination call 0x1a2 (by decide +kernel)
  have target : canonical (s.rip + 386#64) = true := by rw [input.pc, BitVec.add_assoc]; exact exitCanonical
  obtain ⟨pc, regs, mem, alive⟩ := open_tag_length_effect s input.live target
  obtain ⟨text, cap⟩ := input.read_public call
  have length : (textLength s).toNat = call.text.bytes.size := by
    rw [text, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (text_count_fits call)]
  rw [length] at pc
  let checked := execute openTagLength s
  have same (r : GPR) (a : .rax ≠ r) (b : .r15 ≠ r) : checked.regs.get r = s.regs.get r := by
    change (execute openTagLength s).regs.get r = _
    rw [regs, Regs.get_set_ne _ _ _ _ b, Regs.get_set_ne _ _ _ _ a]
  obtain ⟨second, measured, head⟩ := prior.fragment active gates_checked.2.2.1 input.pc image code (open_tag_grants call input) alive
  have tested := FragmentTrace.of_replay head input.pc alive (open_length_data call input)
  have checkLen : (first ++ second).length = 16 := by rw [List.length_append, firstCost, head.event_count]; decide
  by_cases short : call.text.bytes.size < 16
  · have exit : checked.rip = routineAddress base .openPacket + 0x1a2#64 := by
      rw [pc, if_pos short, input.pc, BitVec.add_assoc]; rfl
    have ret : checked.regs.get .rax = 6#64 := by
      change (execute openTagLength s).regs.get .rax = _
      rw [regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r15 ≠ .rax), Regs.get_set_same]
    refine ⟨checked, _, measured, checkLen.trans_le (by decide), ⟨?_, ?_, ?_, alive, mem.trans input.memory,
      (same _ (by decide) (by decide)).trans input.stack, (same _ (by decide) (by decide)).trans input.key,
      (same _ (by decide) (by decide)).trans input.nonce, (same _ (by decide) (by decide)).trans input.text,
      (same _ (by decide) (by decide)).trans input.aad, (same _ (by decide) (by decide)).trans input.output⟩,
      ⟨first, second, [], [], by simp, enter, tested, if_pos short ▸ ⟨rfl, rfl⟩⟩⟩
    · simpa [openGateStatus, short] using exit
    · intro v answer
      simp only [openGateStatus, if_pos short, Option.some.injEq] at answer
      subst v
      exact ret
    · simp [openGateStatus, short]
  have next : checked.rip = routineAddress base .openPacket + 0x34#64 := by
    rw [pc, if_neg short, input.pc, BitVec.add_assoc]; rfl
  have dst : checked.regs.get .r14 = call.cpu.regs.get .r8 := (same _ (by decide) (by decide)).trans input.output
  have capacity : (outputCapacity checked).toNat = call.capacity := by
    have unchanged : outputCapacity checked = outputCapacity s := by
      rw [outputCapacity, outputCapacity, same _ (by decide) (by decide)]
      change (execute openTagLength s).mem.readSize .q _ = _
      rw [mem]
    rw [unchanged, cap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.capacityFits]
  have count : checked.regs.get .r15 = BitVec.ofNat 64 (call.text.bytes.size - 16) := by
    change (execute openTagLength s).regs.get .r15 = _
    rw [regs, Regs.get_set_same]
    apply BitVec.eq_of_toNat_eq
    have enough : (16#64).toNat ≤ (textLength s).toNat := by rw [length]; exact Nat.le_of_not_lt short
    rw [word_difference_of_fit _ _ enough, length]
    have fits : call.text.bytes.size - 16 < 2 ^ 64 := by have := text_count_fits call; omega
    change call.text.bytes.size - 16 = (BitVec.ofNat 64 (call.text.bytes.size - 16)).toNat
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have dest : canonical (checked.rip + 366#64) = true := by rw [next, BitVec.add_assoc]; exact exitCanonical
  let room := execute openCapacity checked
  obtain ⟨capPC, capRegs, capMem, capLive⟩ := open_capacity_effect checked alive dest
  rw [capacity] at capPC
  have stable (r : GPR) (a : .rax ≠ r) (b : .r15 ≠ r) (c : .rcx ≠ r) : room.regs.get r = s.regs.get r := by
    change (execute openCapacity checked).regs.get r = _
    rw [capRegs, Regs.get_set_ne _ _ _ _ c, Regs.get_set_ne _ _ _ _ a, same r a b]
  have capCount : room.regs.get .r15 = BitVec.ofNat 64 (call.text.bytes.size - 16) := by
    change (execute openCapacity checked).regs.get .r15 = _
    rw [capRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .r15),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r15), count]
  have status : room.regs.get .rax = 1#64 := by
    change (execute openCapacity checked).regs.get .rax = _
    rw [capRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rax), Regs.get_set_same]
  obtain ⟨third, replay, limit⟩ := measured.fragment active gates_checked.2.2.2.1 next image code
    (open_capacity_grants call checked alive dst) capLive
  have testedRoom := FragmentTrace.of_replay limit next capLive (open_room_data call checked alive dst)
  have capLen : (first ++ second ++ third).length = 20 := by rw [List.length_append, checkLen, limit.event_count]; decide
  have st := (stable .rsp (by decide) (by decide) (by decide)).trans input.stack
  have ek := (stable .rbx (by decide) (by decide) (by decide)).trans input.key
  have en := (stable .rbp (by decide) (by decide) (by decide)).trans input.nonce
  have et := (stable .r12 (by decide) (by decide) (by decide)).trans input.text
  have ea := (stable .r13 (by decide) (by decide) (by decide)).trans input.aad
  have eo := (stable .r14 (by decide) (by decide) (by decide)).trans input.output
  by_cases small : call.capacity < 24
  · have fail : call.capacity < 24 + (call.text.bytes.size - 16) := by omega
    have exit : room.rip = routineAddress base .openPacket + 0x1a2#64 := by
      rw [capPC, if_pos small, next, BitVec.add_assoc]; rfl
    refine ⟨room, _, replay, capLen.trans_le (by decide), ⟨?_, ?_, ?_, capLive, capMem.trans (mem.trans input.memory),
      st, ek, en, et, ea, eo⟩, ⟨first, second, third, [], by simp, enter, tested,
        if_neg short ▸ ⟨testedRoom, if_pos small ▸ rfl⟩⟩⟩
    · simpa [openGateStatus, short, fail] using exit
    · intro v answer
      simp only [openGateStatus, if_neg short, if_pos fail, Option.some.injEq] at answer
      subst v
      exact status
    · simp [openGateStatus, short, fail]
  have compare : room.rip = routineAddress base .openPacket + 0x46#64 := by
    rw [capPC, if_neg small, next, BitVec.add_assoc]; rfl
  have endCan : canonical (room.rip + (9#64 + 0x153#64)) = true := by
    rw [compare, BitVec.add_assoc]
    exact exitCanonical
  have avail : (room.regs.get .rcx).toNat = call.capacity - 24 := by
    change ((execute openCapacity checked).regs.get .rcx).toNat = _
    rw [capRegs, Regs.get_set_same, word_difference_of_fit, capacity]
    · rfl
    · rw [capacity]
      exact Nat.le_of_not_lt small
  have n : (room.regs.get .r15).toNat = call.text.bytes.size - 16 := by
    rw [capCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := text_count_fits call; omega)]
  have decideRoom : call.capacity - 24 < call.text.bytes.size - 16 ↔
      call.capacity < 24 + (call.text.bytes.size - 16) := by omega
  obtain ⟨pcLast, regsLast, memLast, liveLast⟩ := capacity_against_count_effect room 0x153#64 capLive endCan
  simp only [avail, n, decideRoom] at pcLast
  obtain ⟨tail, run, endReplay⟩ := replay.fragment active gates_checked.2.2.2.2 compare image code (compare_grants _ _ _) liveLast
  refine ⟨_, _, run, ?_, ⟨?_, ?_, ?_, liveLast, memLast.trans (capMem.trans (mem.trans input.memory)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨first, second, third, tail, rfl, enter, tested,
      if_neg short ▸ ⟨testedRoom, if_neg small ▸ FragmentTrace.of_replay endReplay compare liveLast rfl⟩⟩⟩
  · rw [List.length_append, capLen, endReplay.event_count]
    decide
  · rw [pcLast, compare]
    by_cases fail : call.capacity < 24 + (call.text.bytes.size - 16) <;>
      simp [openGateStatus, short, fail, BitVec.add_assoc]
  · intro v answer
    by_cases fail : call.capacity < 24 + (call.text.bytes.size - 16)
    · simp only [openGateStatus, if_neg short, if_pos fail, Option.some.injEq] at answer
      subst v
      rw [regsLast]
      exact status
    · simp [openGateStatus, short, fail] at answer
  · intro _
    rw [regsLast]
    exact capCount
  all_goals rw [regsLast]
  all_goals first | exact st | exact ek | exact en | exact et | exact ea | exact eo

end Crypto.Poly1305.X86_64
