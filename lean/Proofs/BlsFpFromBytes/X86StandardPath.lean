import Proofs.BlsFpFromBytes.X86StandardGrants

namespace Crypto.BlsFpFromBytes.StandardX86_64

open X86 Crypto.Baseline
open Crypto.BlsFpFromBytes.Standard
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (Replay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrFromDigest.X86_64 (observe)
open Crypto.BlsFpCanonical.X86_64 (stack locals nestedEntry)

def edgeEvents (s : Cpu) : List Event :=
  [((prepared s).rip, call, [⟨true, (prepared s).regs.get .rsp - 8#64, 8⟩])]

structure RejectPath {base : Val} (c : Invocation base) (early late : List Event) : Prop where
  entry : Replay wrapperDecoder x86Instructions base c.authority c.cpu (beforeTest ++ [test]) early (decided c.cpu)
  tail : Replay wrapperDecoder x86Instructions base c.authority (decided c.cpu) (tail 10) late (rejection c.cpu)
  linked : LinkedReplay base c.authority c.cpu (early ++ late) (rejection c.cpu)

structure AcceptPath {base : Val} (c : Invocation base) (early argEvents middle late : List Event) : Prop where
  entry : Replay wrapperDecoder x86Instructions base c.authority c.cpu (beforeTest ++ [test]) early (decided c.cpu)
  setup : Replay wrapperDecoder x86Instructions base c.authority (decided c.cpu) validSetup argEvents (prepared c.cpu)
  child : Crypto.BlsFpMul.X86_64.StandardCall.Replay (multiplyBase base) c.authority (called c.cpu)
    Crypto.BlsFpMul.X86_64.StandardCall.stagedCode middle (multiplied c.cpu)
  tail : Replay wrapperDecoder x86Instructions base c.authority (multiplied c.cpu) (tail 0) late (finished c.cpu)
  linked : LinkedReplay base c.authority c.cpu (early ++ argEvents ++ edgeEvents c.cpu ++ middle ++ late) (finished c.cpu)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5500000 in
private theorem entry_replay {base : Val} (c : Invocation base) :
    ∃ early, Replay wrapperDecoder x86Instructions base c.authority c.cpu (beforeTest ++ [test]) early (decided c.cpu) := by
  have effect := decided_effect c.cpu c.live
  have valid : (execute (beforeTest ++ [test]) c.cpu).ms = none := effect.symm ▸ decision_live c
  have atEntry : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨early, replay⟩ := wrapper_replay prefix_checked atEntry c.code c.wrapperCode c.entry_grants valid
  rw [effect] at replay
  exact ⟨early, replay⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 6000000 in
theorem reject_path {base : Val} (c : Invocation base) (invalid : ¬c.valid) :
    ∃ early late, RejectPath c early late := by
  obtain ⟨early, start⟩ := entry_replay c
  let first := wrapper_linked start
  have site : (decided c.cpu).rip = base + BitVec.ofNat 64 199 := by rw [decision_pc, if_neg invalid]
  have sp : (decided c.cpu).regs.get .rsp = locals c.cpu :=
    (decision_reg c .rsp (by decide)).trans (loaded_stack c.cpu)
  obtain ⟨late, last⟩ := wrapper_replay reject_checked site (first.keeps_code c.wrapperCode c.code)
    c.wrapperCode (return_grants c _ 10 (decision_live c) (by decide) sp ⟨199, reject_checked⟩) (reject_effect c).live
  exact ⟨early, late, start, last, first.append (wrapper_linked last)⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 6000000 in
theorem accept_path {base : Val} (c : Invocation base) (valid : c.valid) (ready : CallReady c) :
    ∃ early setup middle late, AcceptPath c early setup middle late := by
  obtain ⟨early, start⟩ := entry_replay c
  let first := wrapper_linked start
  have site : (decided c.cpu).rip = base + BitVec.ofNat 64 160 := by rw [decision_pc, if_pos valid]
  have effect := prepared_effect c
  have setupLive : (execute validSetup (decided c.cpu)).ms = none := effect.symm ▸ prepared_live c
  obtain ⟨setup, args⟩ := wrapper_replay setup_checked site (first.keeps_code c.wrapperCode c.code)
    c.wrapperCode (setup_grants c) setupLive
  rw [effect] at args
  have preCall := first.append (wrapper_linked args)
  have edge := call_replay (prepared c.cpu) (prepared_pc c valid) (preCall.keeps_code c.wrapperCode c.code)
    (prepared_live c) c.target (edge_grant c valid)
  have jump : LinkedReplay base c.authority (prepared c.cpu) (edgeEvents c.cpu) (called c.cpu) := by
    unfold called edgeEvents
    rw [call_effect _ (prepared_pc c valid) (prepared_live c) c.target]
    exact edge
  have pre := preCall.append jump
  have childImage := pre.keeps_code c.calleeCode c.multiplyImage
  have childGrant : Crypto.Poly1305.X86_64.CodeAuthority Crypto.BlsFpMul.Standard.x86Instructions
      (multiplyBase base) c.authority := ⟨c.calleeCode.code, c.calleeCode.separate⟩
  have childPC : (called c.cpu).rip = multiplyBase base + BitVec.ofNat 64 0 := by simpa using ready.pc
  obtain ⟨middle, inside⟩ := Crypto.BlsFpMul.X86_64.StandardCall.fragment_replay
    Crypto.BlsFpMul.X86_64.StandardCall.image_checked childPC childImage childGrant
    (Crypto.BlsFpMul.X86_64.StandardCall.call_grants ready.mul_inputs (c.mul_grants ready)) ready.mul_result.live
  have mid := pre.append (multiply_linked inside)
  have tailPC : (multiplied c.cpu).rip = base + BitVec.ofNat 64 (x86CallOffset + 5) := ready.return_site
  obtain ⟨late, final⟩ := wrapper_replay suffix_checked tailPC (mid.keeps_code c.wrapperCode c.code)
    c.wrapperCode (return_grants c _ 0 ready.mul_result.live (by decide) ready.return_stack ⟨x86CallOffset + 5, suffix_checked⟩) ready.return_facts.live
  exact ⟨early, setup, middle, late, start, args, inside, final, mid.append (wrapper_linked final)⟩

theorem wrapper_observe {base : Val} {authority : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Event} (run : Replay wrapperDecoder x86Instructions base authority s ops events t) :
    observe ops s = some events := by
  induction run with
  | nil => rfl
  | step _ _ _ access _ _ ih => simp [observe, access, ih]

end Crypto.BlsFpFromBytes.StandardX86_64
