import Proofs.Poly1305.X86MacCopy

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (address_delta caller_region_contains_offset read8_of_cell read8_write8 cells_write8_outside DataAccess)
open Crypto.X86_64 (Event byteView byteView_read byteView_write byteView_write64 DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte writeWords_outside)

def macRemainder {base : Word} (call : MacInvocation base) : ByteArray :=
  call.message.bytes.extract (macFullLength call.message.bytes.size) call.message.bytes.size

theorem mac_remainder_size {base : Word} (call : MacInvocation base) :
    (macRemainder call).size = call.message.bytes.size % 16 := by
  rw [macRemainder, ByteArray.size_extract, Nat.min_self, macFullLength]
  exact Nat.mod_eq_sub_div_mul.symm

def macTailBuffer (s : Cpu) : Word := macWorkspace s + 64#64

theorem mac_tail_address (s : Cpu) : macTailBuffer s = (macStackRegion s).base + 144#64 := by
  rw [macTailBuffer, mac_workspace, BitVec.add_assoc]
  rfl

private theorem macTailTarget_eq (s : Cpu) (call : Cpu) (stack : s.regs.get .rsp = macWorkspace call) :
    macTailTarget s = macTailBuffer call := by rw [macTailTarget, stack, macTailBuffer]

structure MacTailSetup (base : Word) (call : MacInvocation base) (content : Mem) (out : Cpu) : Prop where
  pc : out.rip = callPC base .macTail
  live : out.ms = none
  stack : out.regs.get .rsp = macWorkspace call.cpu
  target : out.regs.get .r12 = (macTagRegion call.cpu).base
  stateArg : out.regs.get .rdi = macWorkspace call.cpu
  sourceArg : out.regs.get .rsi = macTailBuffer call.cpu
  controlArg : out.regs.get .rdx = macControl (macWorkspace call.cpu)
  countWord : blocksCountWord out = 16#64
  padWord : blocksPadWord out = 0#64
  message : messageAt (byteView out.mem) (macTailBuffer call.cpu) 16 = macTail (macRemainder call)
  frame : ∀ p, 32 ≤ (p - macTailBuffer call.cpu).toNat → (byteView out.mem).cells p = (byteView content).cells p

theorem mac_guard_grants (a : Authority) (s : Cpu) : DataGrants a macTailGuard s := by
  repeat' first | exact True.intro | refine ⟨⟨[], rfl, by simp⟩, ?_⟩

theorem mac_guard_branch {base : Word} (call : MacInvocation base) (s : Cpu) (pc : s.rip = resume base .macFull) :
    canonical (s.rip + 98#64) = true := by
  have endGuard : s.rip + 98#64 = routineAddress base .authenticate + 0xb1#64 := by
    rw [pc, resume, callPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  rw [endGuard]
  exact ((call.codeGrants .authenticate (by simp [macRoutines])).code 0xb1 (by decide +kernel)).1

theorem mac_guard_pc {base : Word} {s : Cpu} (pc : s.rip = resume base .macFull) :
    s.rip = routineAddress base .authenticate + 0x4f#64 := by
  rw [pc, resume, callPC, BitVec.add_assoc]
  rfl

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 11200000 in
structure MacGuardTrace {base : Word} (call : MacInvocation base) (events : List Event) : Prop where
  trace : ∃ s, s.rip = resume base .macFull ∧ s.ms = none ∧
    (execute macTailGuard s).ms = none ∧ events = observations macTailGuard s

structure MacTailPrepTrace {base : Word} (call : MacInvocation base) (events : List Event) : Prop where
  trace : ∃ guard zero copied g,
    events = g ++ observations macTailSetup guard ++ observations (macTailCopies (macRemainder call).size) zero ++
      observations macTailArgs copied ∧ MacGuardTrace call g ∧
    guard.rip = routineAddress base .authenticate + 0x58#64 ∧ guard.ms = none ∧ guard.regs.get .rsp = macWorkspace call.cpu ∧
    zero.rip = routineAddress base .authenticate + 0x76#64 ∧ zero.ms = none ∧ zero.regs.get .rsp = macWorkspace call.cpu ∧
    zero.regs.get .rcx = 0#64 ∧ macTailCount zero = (macRemainder call).size ∧
    macTailSource zero = (macPayloadRegion call.cpu call.message).base + BitVec.ofNat 64 (macFullLength call.message.bytes.size) ∧
    canonical zero.rip = true ∧ (∀ i < macTailCount zero, 16 ≤ (macTailSource zero + BitVec.ofNat 64 i - macTailTarget zero).toNat) ∧
    copied.rip = routineAddress base .authenticate + 0x86#64 ∧ copied.regs.get .rsp = macWorkspace call.cpu ∧
    copied.regs.get .r14 = BitVec.ofNat 64 (macRemainder call).size ∧ copied.ms = none ∧ (execute macTailArgs copied).ms = none

theorem mac_prepare_tail {base : Word} (call : MacInvocation base) {full : Cpu} {first : List Event}
    (prior : LinkedReplay macRoutines base call.authority call.cpu first full) (state : MacFullResult base call full)
    (nonzero : 0 < (macRemainder call).size) :
    ∃ out events, LinkedReplay macRoutines base call.authority call.cpu (first ++ events) out ∧
      events.length ≤ 91 ∧ MacTailSetup base call full.mem out ∧ MacTailPrepTrace call events := by
  let guard := execute macTailGuard full
  let n := (macRemainder call).size
  have rest : n = call.message.bytes.size % 16 := mac_remainder_size call
  have short : n < 16 := by rw [rest]; omega
  have nFits : n < 2 ^ 64 := by omega
  have countNat : (full.regs.get .r13).toNat = call.message.bytes.size := by
    rw [state.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (length_fits call)]
  obtain ⟨guardMem, guardPC, guardLive, gRegs⟩ := mac_tail_guard_effect full state.live (mac_guard_branch call full state.pc)
  have exactCount : guard.regs.get .r14 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [gRegs, Regs.get_set_same, remainder_mask, countNat, ← rest, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nFits]
  have hasTail : full.regs.get .r13 &&& 15#64 ≠ 0#64 := by
    intro empty
    have zero := congrArg BitVec.toNat empty
    rw [remainder_mask, countNat, ← rest] at zero
    exact (Nat.ne_of_gt nonzero) zero
  have pc := mac_guard_pc state.pc
  have guardAt : guard.rip = routineAddress base .authenticate + 0x58#64 := by
    rw [guardPC, if_neg hasTail, pc, BitVec.add_assoc]
    rfl
  have keep (r : GPR) (other : r ≠ .r14) : guard.regs.get r = full.regs.get r := by
    rw [gRegs]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm other)
  have workspace := (keep .rsp (by decide)).trans state.stack
  have dest := macTailTarget_eq guard call.cpu workspace
  have mac : CallRoutine.authenticate ∈ macRoutines := by simp [macRoutines]
  have code := call.code .authenticate mac
  have codeGrants := call.codeGrants .authenticate mac
  obtain ⟨gEvents, passed, gReplay⟩ := prior.fragment mac mac_fragments_checked.2.2.1 pc code codeGrants
    (mac_guard_grants _ _) guardLive
  have setupData : DataGrants call.authority macTailSetup guard := by
    apply data_grants_of_events (mac_tail_setup_accesses guard guardLive)
    rw [dest, mac_tail_address]
    have one (off : Nat) (fit : off + 8 ≤ 232) :
        DataPermitted call.authority (writeWord ((macStackRegion call.cpu).base + BitVec.ofNat 64 off)) := by
      intro p hit
      obtain ⟨j, hj, rfl⟩ := hit
      change j < 8 at hj
      change Writable call.authority (((macStackRegion call.cpu).base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_write (off + j) (by omega)
    intro a member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact one 144 (by decide)
    · rw [BitVec.add_assoc]
      exact one 152 (by decide)
  obtain ⟨zMem, zPC, zLive, zSP, zIndex, zSource, zTag, zCount⟩ := mac_tail_setup_effect guard guardLive
  obtain ⟨prepEvents, prepared, setupReplay⟩ :=
    passed.fragment mac mac_fragments_checked.2.2.2.1 guardAt code codeGrants setupData zLive
  let zero := execute macTailSetup guard
  have zeroMem : byteView zero.mem = writeWords (byteView full.mem) (macTailBuffer call.cpu) (fun _ => 0#64) 2 := by
    rw [zMem, guardMem, dest, byteView_write64, byteView_write64]
    simp only [writeWords, Nat.reduceMul, BitVec.add_zero]
  have zeroPC : zero.rip = routineAddress base .authenticate + 0x76#64 := by
    rw [zPC, guardAt, BitVec.add_assoc]
    rfl
  have canonicalPC : canonical zero.rip = true := by
    rw [zeroPC]
    exact (codeGrants.code 0x76 (by decide +kernel)).1
  have zeroSP := zSP.trans workspace
  have zeroDest := macTailTarget_eq zero call.cpu zeroSP
  have zeroSource : macTailSource zero =
      (macPayloadRegion call.cpu call.message).base + BitVec.ofNat 64 (macFullLength call.message.bytes.size) := by
    rw [zSource, keep .rbp (by decide), state.source, keep .r13 (by decide), fullLength_mask, countNat]
  have zeroCount : macTailCount zero = n := by
    rw [macTailCount, zCount, exactCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nFits]
  have indexBound (i : Nat) (hi : i < n) : macFullLength call.message.bytes.size + i < call.message.bytes.size := by
    rw [rest, Nat.mod_eq_sub_div_mul] at hi
    unfold macFullLength
    omega
  have inputAway (i : Nat) (hi : i < n) :
      232 ≤ (macTailSource zero + BitVec.ofNat 64 i - (macStackRegion call.cpu).base).toNat := by
    rw [zeroSource, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact payload_away call _ (indexBound i hi)
  have apart (i : Nat) (hi : i < macTailCount zero) :
      16 ≤ (macTailSource zero + BitVec.ofNat 64 i - macTailTarget zero).toNat := by
    rw [zeroCount] at hi
    have away := inputAway i hi
    rw [zeroDest, mac_tail_address, copy_offset_distance _ _ 144 (by omega)]
    omega
  have sourceRead (i : Nat) (hi : i < macTailCount zero) :
      Readable call.authority (macTailSource zero + BitVec.ofNat 64 i) := by
    rw [zeroSource, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply call.payloadRead
    apply caller_region_contains_offset _ (payload_extent call)
    exact indexBound i (zeroCount ▸ hi)
  have targetWrite (i : Nat) (hi : i < macTailCount zero) :
      Writable call.authority (macTailTarget zero + BitVec.ofNat 64 i) := by
    rw [zeroDest, mac_tail_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [zeroCount] at hi
    exact call.stack_write (144 + i) (by omega)
  have pos : 0 < macTailCount zero := by rw [zeroCount]; exact nonzero
  have small : macTailCount zero < 16 := by rw [zeroCount]; exact short
  have fit : n ≤ macTailCount zero := by rw [zeroCount]
  obtain ⟨copies, executed⟩ := mac_copy_replay zero n zeroPC (prepared.keeps_code codeGrants code) codeGrants
    zLive canonicalPC zIndex pos small fit apart sourceRead targetWrite
  let copied := execute (macTailCopies n) zero
  have folded := mac_copy_prefix zero n zLive canonicalPC zIndex pos small fit apart
  have copiedPC : copied.rip = routineAddress base .authenticate + 0x86#64 := by
    rw [folded.pc, zeroCount, if_neg (Nat.lt_irrefl _), zeroPC, BitVec.add_assoc]
    rfl
  have copiedSP := folded.stack.trans zeroSP
  have copiedDest := macTailTarget_eq copied call.cpu copiedSP
  have copiedCount := folded.count.trans (zCount.trans exactCount)
  have front := prepared.append (executed.linked (r := .authenticate) mac)
  have marker : DataGrants call.authority macTailArgs copied := by
    apply data_grants_of_events (mac_tail_args_accesses copied folded.live)
    rw [copiedDest, copiedCount, mac_tail_address, BitVec.add_assoc, ← BitVec.ofNat_add, copiedSP, mac_control_address]
    intro access hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · intro p hp
      obtain ⟨j, hj, rfl⟩ := hp
      change j < 1 at hj
      rw [show j = 0 by omega, BitVec.add_zero]
      exact call.stack_write (144 + n) (by omega)
    · exact mac_control_word_write call copied copiedSP 160 (by decide)
    · rw [mac_workspace, BitVec.add_assoc]
      exact mac_control_word_write call copied copiedSP 168 (by decide)
  obtain ⟨mem, pcOut, running, spOut, rdi, rsi, rdx, r12⟩ := mac_tail_args_effect copied folded.live
  obtain ⟨suffix, run, last⟩ := front.fragment mac mac_fragments_checked.2.2.2.2.2.1 copiedPC code codeGrants marker running
  let out := execute macTailArgs copied
  let marked := copied.mem.write (macTailBuffer call.cpu + BitVec.ofNat 64 n) 1#8
  have memory : out.mem = macControlMemory marked (macWorkspace call.cpu) 16#64 0#64 := by
    rw [mem, copiedDest, copiedCount, copiedSP]
  have ctrl : out.regs.get .rdx = macControl (macWorkspace call.cpu) := rdx.trans (congrArg macControl copiedSP)
  have controlBase : macControl (macWorkspace call.cpu) = macTailBuffer call.cpu + 16#64 := by
    rw [macControl, macTailBuffer, BitVec.add_assoc]; rfl
  have countWord : blocksCountWord out = 16#64 := by
    rw [blocksCountWord, ctrl, memory, mac_control_memory_low]
  have padWord : blocksPadWord out = 0#64 := by
    rw [blocksPadWord, ctrl, memory, mac_control_memory_high]
  have input : messageAt (byteView full.mem) (macTailSource zero) n = macRemainder call := by
    have serial : messageAt (byteView full.mem) (macTailSource zero) n =
        messageAt (macInitialMemory call) (macTailSource zero) n := by
      apply messageAt_congr
      intro i hi
      have d := inputAway i hi
      apply read8_of_cell
      refine state.frame _ (by omega) ?_ ?_
      · rw [mac_workspace, copy_offset_distance _ _ 80 (by omega)]
        omega
      · rw [mac_control_address, copy_offset_distance _ _ 160 (by omega)]
        omega
    rw [serial, zeroSource, macRemainder, ← mac_initial_payload call, messageAt_extract, messageAt_size,
      Nat.min_self, rest, Nat.mod_eq_sub_div_mul]
    rfl
  have padded (i : Nat) (hi : i < 16) :
      (byteView zero.mem).read8 (macTailBuffer call.cpu + BitVec.ofNat 64 i) = 0#8 := by
    let lane : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩
    have addr : macTailBuffer call.cpu + BitVec.ofNat 64 i =
        macTailBuffer call.cpu + BitVec.ofNat 64 (8 * (i / 8)) + BitVec.ofNat 64 lane.val := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      dsimp [lane]
      omega
    rw [zeroMem, addr, writeWords_byte _ _ _ 2 (i / 8) lane (by omega) (by decide)]
    simp
  have bytes (i : Nat) (hi : i < 16) :
      (byteView out.mem).read8 (macTailBuffer call.cpu + BitVec.ofNat 64 i) =
        if i < n then (byteView full.mem).read8 (macTailSource zero + BitVec.ofNat 64 i) else if i = n then 1#8 else 0#8 := by
    have hit : (macTailBuffer call.cpu + BitVec.ofNat 64 i = macTailBuffer call.cpu + BitVec.ofNat 64 n) ↔ i = n := by
      rw [BitVec.add_right_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt nFits]
    have away : 16 ≤ (macTailBuffer call.cpu + BitVec.ofNat 64 i - macControl (macWorkspace call.cpu)).toNat := by
      rw [controlBase, ← BitVec.sub_sub, address_delta, BitVec.toNat_sub, BitVec.toNat_ofNat]
      rw [show (BitVec.ofNat 64 i).toNat = i from (BitVec.toNat_ofNat _ _).trans
        (Nat.mod_eq_of_lt (by omega : i < 2 ^ 64))]
      omega
    rw [memory, read8_of_cell _ (mac_control_memory_outside _ _ _ _ _ away)]
    simp only [marked, byteView_write, read8_write8, hit]
    by_cases less : i < n
    · rw [if_neg (by omega : i ≠ n), if_pos less, ← zeroDest, byteView_read, folded.bytes i less, ← byteView_read]
      apply read8_of_cell
      rw [zeroMem]
      apply writeWords_outside
      have away := apart i (zeroCount.symm ▸ less)
      rwa [zeroDest] at away
    · rw [if_neg less]
      by_cases equal : i = n
      · simp [equal]
      · rw [if_neg equal]
        have safe := folded.frame (macTailBuffer call.cpu + BitVec.ofNat 64 i) (by
          rw [zeroDest, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega)
        rw [byteView_read, safe, ← byteView_read, if_neg equal]
        exact padded i hi
  have tailData : messageAt (byteView out.mem) (macTailBuffer call.cpu) 16 = macTail (macRemainder call) := by
    rw [← input]
    exact messageAt_macTail _ _ _ _ n short bytes
  have copyCost (k : Nat) : (macTailCopies k).length = 5 * k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [macTailCopies, List.length_append, ih]
      change 5 * k + 5 = 5 * (k + 1)
      omega
  refine ⟨out, gEvents ++ prepEvents ++ copies ++ suffix, by simpa only [List.append_assoc] using run, ?_,
    ⟨?_, running, spOut.trans copiedSP, r12.trans (folded.tag.trans (zTag.trans ((keep .r12 (by decide)).trans state.target))),
      rdi.trans copiedSP, rsi.trans copiedDest, ctrl, countWord, padWord, tailData, ?_⟩, ?_⟩
  · rw [List.length_append, List.length_append, List.length_append, gReplay.event_count, setupReplay.event_count,
      executed.event_count, last.event_count, copyCost]
    change 3 + 6 + 5 * n + 7 ≤ _
    omega
  · rw [pcOut, copiedPC, BitVec.add_assoc]
    rfl
  · intro p away
    have apart : 16 ≤ (p - macControl (macWorkspace call.cpu)).toNat := by
      rw [controlBase, copy_offset_distance _ _ 16 (by omega)]
      omega
    rw [memory, mac_control_memory_outside _ _ _ _ _ apart]
    dsimp only [marked]
    rw [byteView_write, cells_write8_outside]
    · have keep := folded.frame p (by rw [zeroDest]; omega)
      have same : (byteView copied.mem).cells p = (byteView zero.mem).cells p :=
        congrArg (fun byte => some (none, byte)) keep
      rw [same]
      rw [zeroMem]
      exact writeWords_outside _ _ _ 2 p (by omega)
    · intro hit
      rw [hit, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nFits] at away
      omega

  · refine ⟨guard, zero, copied, gEvents, by
      rw [setupReplay.observations_eq, executed.observations_eq, last.observations_eq],
      ⟨full, state.pc, state.live, guardLive, gReplay.observations_eq⟩, ?_, guardLive, ?_,
      zeroPC, zLive, zeroSP, zIndex, zeroCount, ?_, canonicalPC, apart, copiedPC, copiedSP, ?_, folded.live, running⟩
    · exact guardAt
    · exact workspace
    · exact zeroSource
    · exact folded.count.trans (zCount.trans exactCount)

end Crypto.Poly1305.X86_64
