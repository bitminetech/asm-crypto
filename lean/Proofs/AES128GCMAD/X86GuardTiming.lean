import Proofs.AES128GCMAD.X86GuardResult
import Proofs.AES128GCMAD.X86AuthTiming
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.AES128GCMAD.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state move move_effect immediate immediate_effect
  loadWord load_word_effect)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeAddresses returnCode)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapperEnter wrapperStack wrapperOutputCapacity)
open Crypto.AES128CTR.X86_64 (observations observations_append observations_length ctrAccesses caller_enter_public caller_return_public)

private theorem wrapper_load (s : Cpu) (dst src : GPR) (off : Val) (len : Nat) :
    ctrAccesses s (loadWord dst src off len) = some [⟨false, s.regs.get src + off, 8⟩] := by
  change some [(⟨false, (fromReg src off).addr s (s.rip + BitVec.ofNat 64 len), 8⟩ : Crypto.ARM64.Imported.DataAccess)] = _
  simp [fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

set_option maxRecDepth 11000 in
private theorem input_trace (s : Cpu) (live : s.ms = none) :
    observations inputHeader s = staticEvents s.rip inputHeader
      [[], [], [], [], [], [], [⟨false, s.regs.get .rdx + 16#64, 8⟩]] := by
  have mov (u : Cpu) (dst src : GPR) : ctrAccesses u (move dst src) = some [] := rfl
  have status (u : Cpu) : ctrAccesses u (immediate .rax 3#64) = some [] := rfl
  simp only [inputHeader, observations, mov, status, wrapper_load, Option.getD_some]
  rw [move_effect _ .rbx .rdi live, move_effect _ .rbp .rsi (by exact live), move_effect _ .r12 .rdx (by exact live),
    move_effect _ .r13 .rcx (by exact live), move_effect _ .r14 .r8 (by exact live), immediate_effect _ .rax 3#64 rfl (by exact live)]
  simp (config := {decide := true}) only [staticEvents, rangeAddresses, move, loadWord, immediate,
    List.zip_cons_cons, List.zip_nil_left, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

private theorem input_guard_trace (s : Cpu) (live : s.ms = none) :
    observations [subtractTag, checkSealed] s = [(s.rip, subtractTag, []), (s.rip + 4#64, checkSealed, [])] := by
  have pc : (step subtractTag s).rip = s.rip + 4#64 := by rw [subtractTag, subtract_step _ _ _ live]
  change [(s.rip, subtractTag, []), ((step subtractTag s).rip, checkSealed, [])] = _
  rw [pc]

private theorem cap_guard_trace (s : Cpu) (live : s.ms = none) :
    observations (outputHeader ++ [subtractHeader, checkCapacity]) s =
      staticEvents s.rip (outputHeader ++ [subtractHeader, checkCapacity]) [[], [⟨false, s.regs.get .r14, 8⟩], [], []] := by
  have status (u : Cpu) : ctrAccesses u (immediate .rax 1#64) = some [] := rfl
  have sub (u : Cpu) : ctrAccesses u subtractHeader = some [] := rfl
  have branch (u : Cpu) : ctrAccesses u checkCapacity = some [] := rfl
  have placed := immediate_effect s .rax 1#64 rfl live
  have afterStatus : (step (immediate .rax 1#64) s).ms = none := by rw [placed]; exact live
  have loaded := load_word_effect _ .rcx .r14 0#64 3 afterStatus
  have afterLoad : (step (loadWord .rcx .r14 0#64 3) (step (immediate .rax 1#64) s)).ms = none := by
    rw [loaded]
    exact afterStatus
  have reduced := subtract_step _ .rcx 24#64 afterLoad
  simp only [outputHeader, List.cons_append, List.nil_append, observations, status, wrapper_load, sub, branch, Option.getD_some,
    staticEvents, rangeAddresses, List.zip_cons_cons, List.zip_nil_left]
  change (_, _, _) :: (_, _, _) :: (_, _, _) ::
    [((step subtractHeader (step (loadWord .rcx .r14 0#64 3) (step (immediate .rax 1#64) s))).rip, _, _)] = _
  have reduced' : step subtractHeader (step (loadWord .rcx .r14 0#64 3) (step (immediate .rax 1#64) s)) = _ := reduced
  rw [reduced', loaded, placed]
  simp (config := {decide := true}) only [Regs.get_set_ne, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd,
    show (immediate .rax 1#64).len = 5 from rfl, show (loadWord .rcx .r14 0#64 3).len = 3 from rfl,
    show subtractHeader.len = 4 from rfl]

private theorem size_guard_trace (s : Cpu) (live : s.ms = none) :
    observations [compareLength, checkLength] s = [(s.rip, compareLength, []), (s.rip + 3#64, checkLength, [])] := by
  have pc : (step compareLength s).rip = s.rip + 3#64 := by
    simp [compareLength, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setFlags]
  change [(s.rip, compareLength, []), ((step compareLength s).rip, checkLength, [])] = _
  rw [pc]

private theorem through_sealed_public {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    throughSealedEvents a.cpu = throughSealedEvents b.cpu := by
  have pc := a.pc.trans b.pc.symm
  have stack := same.registers .rsp (by simp)
  have entered := caller_enter_public 824#64 7 pc stack a.live b.live
  have prepA := caller_enter_execution a.cpu 824#64 7 a.live
  have prepB := caller_enter_execution b.cpu 824#64 7 b.live
  obtain ⟨liveA, pcA, regsA, _⟩ := entered_caller_state a.cpu 824#64 7
  obtain ⟨liveB, pcB, regsB, _⟩ := entered_caller_state b.cpu 824#64 7
  have headers : observations inputHeader (wrapperEnter a.cpu) = observations inputHeader (wrapperEnter b.cpu) := by
    change observations inputHeader (execute (callerEnter 824#64 7) a.cpu) = _
    rw [prepA, show wrapperEnter b.cpu = _ from prepB, input_trace _ (liveA.trans a.live), input_trace _ (liveB.trans b.live),
      pcA, pcB, pc, regsA, regsB]
    simp (config := {decide := true}) only [Regs.get_set_ne, same.registers .rdx (by simp)]
  have A := (read_sealed a).2
  have B := (read_sealed b).2
  rw [throughSealedEvents, throughSealedEvents, observations_append, observations_append, entered]
  change (_ ++ observations inputHeader (wrapperEnter a.cpu)) ++ _ =
    (_ ++ observations inputHeader (wrapperEnter b.cpu)) ++ _
  rw [headers, input_guard_trace _ A.live, input_guard_trace _ B.live, A.pc, B.pc]

private theorem through_capacity_public {base : Val} {a b : Invocation base} (same : SamePublic a b)
    (hasTagA : 16 ≤ a.sealed.bytes.size) (hasTagB : 16 ≤ b.sealed.bytes.size) :
    throughCapacityEvents a.cpu = throughCapacityEvents b.cpu := by
  have A := (check_sealed_linked a (read_sealed a).1 (read_sealed a).2).2
  have B := (check_sealed_linked b (read_sealed b).1 (read_sealed b).2).2
  rw [throughCapacityEvents, throughCapacityEvents, through_sealed_public same]
  change _ ++ observations (outputHeader ++ [subtractHeader, checkCapacity]) (checkedSealed (readSealed a.cpu)) =
    _ ++ observations (outputHeader ++ [subtractHeader, checkCapacity]) (checkedSealed (readSealed b.cpu))
  rw [cap_guard_trace _ A.live, cap_guard_trace _ B.live, A.pc, B.pc,
    if_neg (Nat.not_lt.mpr hasTagA), if_neg (Nat.not_lt.mpr hasTagB),
    A.arguments.output, B.arguments.output, same.registers .r8 (by simp)]

theorem through_length_public {base : Val} {a b : Invocation base} (same : SamePublic a b)
    (hasTagA : 16 ≤ a.sealed.bytes.size) (hasTagB : 16 ≤ b.sealed.bytes.size)
    (headerA : 24 ≤ (wrapperOutputCapacity a.cpu).toNat) (headerB : 24 ≤ (wrapperOutputCapacity b.cpu).toNat) :
    throughLengthEvents a.cpu = throughLengthEvents b.cpu := by
  obtain ⟨prefixA, startA⟩ := read_sealed a
  obtain ⟨prefixB, startB⟩ := read_sealed b
  obtain ⟨sealedA, aReady⟩ := check_sealed_linked a prefixA startA
  obtain ⟨sealedB, bReady⟩ := check_sealed_linked b prefixB startB
  have A := (check_capacity_linked a (prefixA.append sealedA) aReady hasTagA).2
  have B := (check_capacity_linked b (prefixB.append sealedB) bReady hasTagB).2
  rw [throughLengthEvents, throughLengthEvents, through_capacity_public same hasTagA hasTagB]
  change _ ++ observations [compareLength, checkLength] (checkedCapacity (checkedSealed (readSealed a.cpu))) =
    _ ++ observations [compareLength, checkLength] (checkedCapacity (checkedSealed (readSealed b.cpu)))
  rw [size_guard_trace _ A.live, size_guard_trace _ B.live, A.pc, B.pc,
    if_neg (Nat.not_lt.mpr headerA), if_neg (Nat.not_lt.mpr headerB)]

set_option maxRecDepth 11000 in
theorem rejected_public {base : Val} {a b : Invocation base} (same : SamePublic a b)
    (reject : a.sealed.bytes.size < 16 ∨ (wrapperOutputCapacity a.cpu).toNat < 24 + (a.sealed.bytes.size - 16)) :
    rejectedEvents a = rejectedEvents b := by
  obtain ⟨prefixA, headA⟩ := read_sealed a
  obtain ⟨prefixB, headB⟩ := read_sealed b
  obtain ⟨sealA, seenA⟩ := check_sealed_linked a prefixA headA
  obtain ⟨sealB, seenB⟩ := check_sealed_linked b prefixB headB
  have work := common_workspace same
  have finish {s t : Cpu} (pcA : s.rip = wrapperPC base exitOffset) (pcB : t.rip = wrapperPC base exitOffset)
      (spA : s.regs.get .rsp = wrapperStack a.cpu) (spB : t.regs.get .rsp = wrapperStack b.cpu)
      (liveA : s.ms = none) (liveB : t.ms = none) :=
    caller_return_public 824#64 7 (pcA.trans pcB.symm) (spA.trans (work.trans spB.symm)) liveA liveB
  by_cases shortA : a.sealed.bytes.size < 16
  · have shortB : b.sealed.bytes.size < 16 := same.inputCount ▸ shortA
    have pcA : (afterSealed a.cpu).rip = wrapperPC base exitOffset := by simpa only [if_pos shortA] using seenA.pc
    have pcB : (afterSealed b.cpu).rip = wrapperPC base exitOffset := by simpa only [if_pos shortB] using seenB.pc
    rw [rejectedEvents, rejectedEvents, if_pos shortA, if_pos shortB, through_sealed_public same,
      finish pcA pcB seenA.stack seenB.stack seenA.live seenB.live]
  · have shortB : ¬ b.sealed.bytes.size < 16 := same.inputCount ▸ shortA
    have tagA := Nat.le_of_not_gt shortA
    have tagB := Nat.le_of_not_gt shortB
    have tooSmallA := reject.resolve_left shortA
    have tooSmallB : (wrapperOutputCapacity b.cpu).toNat < 24 + (b.sealed.bytes.size - 16) := by
      rw [← same.capacity, ← same.inputCount]
      exact tooSmallA
    obtain ⟨capA, hdrA⟩ := check_capacity_linked a (prefixA.append sealA) seenA tagA
    obtain ⟨capB, hdrB⟩ := check_capacity_linked b (prefixB.append sealB) seenB tagB
    by_cases smallA : (wrapperOutputCapacity a.cpu).toNat < 24
    · have smallB : (wrapperOutputCapacity b.cpu).toNat < 24 := same.capacity ▸ smallA
      have pcA : (afterCapacity a.cpu).rip = wrapperPC base exitOffset := by simpa only [if_pos smallA] using hdrA.pc
      have pcB : (afterCapacity b.cpu).rip = wrapperPC base exitOffset := by simpa only [if_pos smallB] using hdrB.pc
      rw [rejectedEvents, rejectedEvents, if_neg shortA, if_neg shortB, if_pos smallA, if_pos smallB,
        through_capacity_public same tagA tagB, finish pcA pcB hdrA.stack hdrB.stack hdrA.live hdrB.live]
    · have smallB : ¬ (wrapperOutputCapacity b.cpu).toNat < 24 := same.capacity ▸ smallA
      have bytesA := Nat.le_of_not_gt smallA
      have bytesB := Nat.le_of_not_gt smallB
      obtain ⟨_, measuredA⟩ := check_output_length_linked a ((prefixA.append sealA).append capA) hdrA tagA bytesA
      obtain ⟨_, measuredB⟩ := check_output_length_linked b ((prefixB.append sealB).append capB) hdrB tagB bytesB
      have pcA : (afterLength a.cpu).rip = wrapperPC base exitOffset := by simpa only [if_pos tooSmallA] using measuredA.pc
      have pcB : (afterLength b.cpu).rip = wrapperPC base exitOffset := by simpa only [if_pos tooSmallB] using measuredB.pc
      rw [rejectedEvents, rejectedEvents, if_neg shortA, if_neg shortB, if_neg smallA, if_neg smallB,
        through_length_public same tagA tagB bytesA bytesB,
        finish pcA pcB measuredA.stack measuredB.stack measuredA.live measuredB.live]

theorem guards_length (s : Cpu) : (throughLengthEvents s).length = 22 := by
  simp only [throughLengthEvents, throughCapacityEvents, throughSealedEvents, List.length_append, observations_length]
  rfl

theorem rejected_length {base : Val} (call : Invocation base) : (rejectedEvents call).length ≤ 30 := by
  unfold rejectedEvents
  split
  · simp only [throughSealedEvents, List.length_append, observations_length]
    decide +kernel
  · split
    · simp only [throughCapacityEvents, throughSealedEvents, List.length_append, observations_length]
      decide +kernel
    · rw [List.length_append, guards_length, observations_length]
      decide +kernel

end Crypto.AES128GCMAD.X86_64
