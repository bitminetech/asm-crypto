import Proofs.Poly1305.X86AeadLinked
import Proofs.ChaCha20.X86XorStandard

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (BlockEntry BlockAuthority BlockResult runBlock block_serial block_replay blockPath
  XorReplayResources LinkedImage XorResult xorPath runXor xor_path xor_serial xor_data linkedImageByte xorBufferState xorWholePath xorPrefix xor_prefix_path xor_prefix_events
  xorPrefixEvents xor_prefix_effect xorCounterAddress xorCountAddress xorOffset permittedData observations_append data_append)

theorem chacha_addresses (base : Word) :
    routineAddress base .chaCha20Xor =
      routineAddress base .chaCha20 + BitVec.ofNat 64 Crypto.ChaCha20.X86_64.xorOffset := by
  simp only [routineAddress, routineOffset, chachaXorOffset, BitVec.ofNat_add, BitVec.add_assoc]

theorem AeadReplay.keeps_code {mode base authority s t events}
    (run : AeadReplay mode base authority s events t) {bytes : List (Array UInt8)} {address : Val}
    (grant : CodeAuthority bytes address authority) (source : loaded bytes address s) : loaded bytes address t := by
  intro i hi
  let p := address + BitVec.ofNat 64 i
  have stays := run.keeps_unwritable p (grant.separate p (grant.code i hi).2)
  exact (congrArg UInt8.ofBitVec stays).trans (source i hi)

theorem AeadReplay.callReady {mode base s t events} (call : AeadInvocation base mode)
    (run : AeadReplay mode base call.authority s events t)
    (origin : s = call.cpu) (label : CallLabel) (member : label.caller ∈ aeadRoutines mode)
    (callee : label.callee ∈ aeadRoutines mode) (pc : t.rip = callPC base label) (live : t.ms = none)
    (stack : t.regs.get .rsp = aeadWorkspace call.cpu) : CallReady base label call.authority t := by
  subst s
  have front := call.codeGrants _ member
  have back := call.codeGrants _ callee
  have fromCode := run.keeps_code front (call.code _ member)
  have toCode := run.keeps_code back (call.code _ callee)
  have inside : (encoding label).offset + 5 <
      Crypto.Keccak256.byteLength (routineInstructions label.caller) := by cases label <;> decide +kernel
  have link (j : Nat) (hj : j < 8) :
      Writable call.authority (t.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) := by
    rw [stack, aead_workspace, show (aeadStack call.cpu).base + 136#64 - 8#64 = (aeadStack call.cpu).base + 128#64 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.stack_write (128 + j) (by omega)
  have permits := show Crypto.HMACSHA256.X86_64.PermittedAccesses call.authority t (callInstruction label)
      [⟨true, t.regs.get .rsp - 8#64, 8⟩] from by
    constructor
    · intro p here
      obtain ⟨j, hj, rfl⟩ := here
      change j < 5 at hj
      rw [pc, callPC, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact front.code _ (by omega)
    · intro access seen p applies
      obtain rfl := List.mem_singleton.mp seen
      obtain ⟨j, hj, rfl⟩ := applies
      exact link j hj
  have target : canonical (routineAddress base label.callee) = true := by
    have n : 0 < Crypto.Keccak256.byteLength (routineInstructions label.callee) := by cases label <;> decide +kernel
    simpa only [BitVec.add_zero] using (back.code 0 n).1
  have entry : canonical (resume base label) = true := by
    rw [resume, callPC, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (front.code _ inside).1
  have jump := call_replay label t member pc fromCode live target permits
  have readyCode := jump.keeps_code back toCode
  exact ⟨pc, live, fromCode, readyCode, target, entry, permits, front.separate⟩

theorem aead_block_call {base mode a} (label : CallLabel) (s : Cpu) (site : CallReady base label a s)
    (kind : label.callee = .chaCha20) (member : label.caller ∈ aeadRoutines mode)
    (entry : BlockEntry (enteredCall base label s))
    (image : Crypto.ChaCha20.X86_64.loaded (routineAddress base .chaCha20) (enteredCall base label s))
    (grants : BlockAuthority (routineAddress base .chaCha20) (enteredCall base label s) a) :
    let inside := enteredCall base label s
    let out := runBlock inside
    ∃ events : List Event, AeadReplay mode base a s events out ∧
      Crypto.ChaCha20.X86_64.BlockReplay (routineAddress base .chaCha20) a inside blockPath events.tail out ∧
      BlockResult inside out ∧ out.rip = resume base label ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      events = callTrace label s ++ events.tail := by
  let inside := enteredCall base label s
  have pc : inside.rip = routineAddress base .chaCha20 := by simp only [inside, enteredCall, kind]
  obtain ⟨events, body⟩ := block_replay pc entry image a grants site.separation
  have result := block_serial inside entry
  have live : (runBlock inside).ms = none :=
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp result.live)
  refine ⟨callTrace label s ++ events, .append (.poly (site.start member)) (.block body live),
    body, result, result.returns.trans (enteredCall_return base label s), ?_, rfl⟩
  rw [result.stack]
  simp only [inside, enteredCall, Regs.get_set_same, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem aead_xor_call {base mode a} (label : CallLabel) (s : Cpu) (site : CallReady base label a s)
    (member : label.caller ∈ aeadRoutines mode)
    (resources : XorReplayResources (routineAddress base .chaCha20) (xorBufferState (enteredCall base label s)) a)
    (image : LinkedImage (routineAddress base .chaCha20) (enteredCall base label s))
    (pc : (enteredCall base label s).rip = Crypto.ChaCha20.atByte (routineAddress base .chaCha20) xorOffset)
    (counter : Crypto.ChaCha20.X86_64.RegionGrants a false (xorCounterAddress (enteredCall base label s)) 4)
    (count : Crypto.ChaCha20.X86_64.RegionGrants a false (xorCountAddress (enteredCall base label s)) 8)
    (fetchGrants : ∀ p, linkedImageByte (routineAddress base .chaCha20) p → canonical p = true ∧ a.executable p) :
    let called := enteredCall base label s
    let inside := xorBufferState called
    let out := runXor inside
    ∃ events : List Event, AeadReplay mode base a s events out ∧
      Crypto.ChaCha20.X86_64.LinkedReplay (routineAddress base .chaCha20) a called (xorWholePath called) events.tail out ∧
      XorResult inside out ∧ out.rip = resume base label ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      events = callTrace label s ++ events.tail := by
  let called := enteredCall base label s
  let inside := xorBufferState called
  have live : called.ms = none := resources.entry.live
  have front := xor_prefix_path (routineAddress base .chaCha20) called pc live
  have path := front.append (xor_path inside resources.entry resources.pc)
  have result := xor_serial inside resources.entry
  have input : permittedData a (Crypto.ChaCha20.X86_64.observations xorPrefix called) := by
    rw [xor_prefix_events called live]
    intro e event access seen p byte
    simp only [xorPrefixEvents, List.mem_cons, List.not_mem_nil, or_false] at event
    rcases event with rfl | rfl | rfl | rfl
    · simp only [List.mem_singleton] at seen
      subst access
      obtain ⟨i, hi, rfl⟩ := byte
      exact counter i hi
    · simp only [List.mem_singleton] at seen
      subst access
      obtain ⟨i, hi, rfl⟩ := byte
      exact count i hi
    · contradiction
    · contradiction
  have data : permittedData a (Crypto.ChaCha20.X86_64.observations (xorWholePath called) called) := by
    rw [xorWholePath, Crypto.ChaCha20.X86_64.observations_append, xor_prefix_effect called live, data_append]
    exact ⟨input, xor_data resources⟩
  have body := path.replay image result.live
    (fun e member => ⟨path.fetch_grants fetchGrants e member, data e member⟩)
    (fun p hit => site.separation p (fetchGrants p hit).2)
  refine ⟨callTrace label s ++ Crypto.ChaCha20.X86_64.observations (xorWholePath called) called,
    .append (.poly (site.start member)) (.cipher body result.live), body, result,
    result.returns.trans (enteredCall_return base label s), ?_, rfl⟩
  rw [result.stack]
  simp (config := {decide := true}) only [inside, xorBufferState, called, enteredCall, Regs.get_set_ne,
    Regs.get_set_same, BitVec.sub_add_cancel]

end Crypto.Poly1305.X86_64
