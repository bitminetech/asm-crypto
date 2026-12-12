import Proofs.Ed25519Hash.X86Trace
import Proofs.Ed25519PublicKey.X86FragmentFromText
import Proofs.SHA512Block.X86SeedCopyPublicTrace

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment)
open Crypto.SHA512Block.X86_64 (seedDecode seedCall seedCallAccess seedCall_replays SeedCallPlacement MachineSeedAccess blockObservation seedReplay_observed)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (decodeAt)

inductive HashCall where
  | init | prefix | message | final

def HashCall.offset : HashCall → Nat
  | .init => 74
  | .prefix => 90
  | .message => 101
  | .final => 112

def HashCall.argumentOffset : HashCall → Nat
  | .init => 71
  | .prefix => 79
  | .message => 95
  | .final => 106

def HashCall.childOffset : HashCall → Val
  | .init => 80
  | .prefix | .message => 176
  | .final => 496

def HashCall.arguments : HashCall → List Instr
  | .init => initArgs
  | .prefix => prefixArgs
  | .message => messageArgs
  | .final => finalArgs

def HashCall.displacement (site : HashCall) (profile : LinkProfile) : Val :=
  shaBaseOffset profile + site.childOffset - BitVec.ofNat 64 (site.offset + 5)

def HashCall.entry (site : HashCall) (profile : LinkProfile) (s : Cpu) :=
  X86.step (seedCall (site.displacement profile)) (run site.arguments s)

def HashCall.argumentTwo (site : HashCall) (s : Cpu) : Val :=
  match site with
  | .init => s.regs.get .rsi
  | .prefix => s.regs.get .rsp + 208#64
  | .message => s.regs.get .rbp
  | .final => s.regs.get .rbx

theorem HashCall.checked (site : HashCall) (profile : LinkProfile) :
    checkedFragment seedDecode (image profile).toList site.argumentOffset site.arguments = true := by
  cases site <;> cases profile <;> decide +kernel

theorem HashCall.callDecoded (site : HashCall) (profile : LinkProfile) :
    decodeAt seedDecode (image profile).toList site.offset = some (seedCall (site.displacement profile)) := by
  cases site <;> cases profile <;> decide +kernel

set_option maxRecDepth 8192 in
theorem HashCall.argument_effect (site : HashCall) (s : Cpu) (live : s.ms = none) :
    let staged := run site.arguments s
    staged.rip = s.rip + BitVec.ofNat 64 (site.offset - site.argumentOffset) ∧
      staged.ms = none ∧ staged.mem = s.mem ∧
      staged.regs.get .rsp = s.regs.get .rsp ∧ staged.regs.get .rdi = s.regs.get .rsp ∧
      staged.regs.get .rsi = site.argumentTwo s ∧
      (∀ r, r ≠ .rdi → r ≠ .rsi → staged.regs.get r = s.regs.get r) := by
  cases site <;>
    simp (config := {decide := true}) [HashCall.arguments, HashCall.offset, HashCall.argumentOffset, argumentTwo,
      initArgs, prefixArgs, messageArgs, finalArgs, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView,
      Cpu.readMem, Ea.addr, Ea.offset, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]
  all_goals intro r first second; simp [Regs.get_set_ne, Ne.symm first, Ne.symm second]

structure Called (profile : LinkProfile) (base : Val) (site : HashCall) (s child : Cpu) : Prop where
  pc : child.rip = base + shaBaseOffset profile + site.childOffset
  returnWord : child.mem.readSize .q (child.regs.get .rsp) = base + BitVec.ofNat 64 (site.offset + 5)
  live : child.ms = none
  stack : child.regs.get .rsp = s.regs.get .rsp - 8#64

theorem HashCall.handoff {profile base authority} (site : HashCall) (s : Cpu)
    (setup : MachineSeedAccess seedDecode (image profile).toList base authority s site.arguments)
    (call : SeedCallPlacement (image profile).toList base authority (run site.arguments s) site.offset (site.displacement profile)) :
    ∃ events, Replay profile base authority s events (site.entry profile s) ∧
      Called profile base site s (site.entry profile s) ∧ events.length = site.arguments.length + 1 := by
  have p := Crypto.SHA512Block.X86_64.seedReplay_observed setup
  have active : s.ms = none := by
    cases site <;> cases setup with | next first _ => exact first.live
  have shape := site.argument_effect s active
  have edge := seedCall_replays (image profile).toList base authority (run site.arguments s) site.offset
    (site.displacement profile) (by cases site <;> decide) (site.callDecoded profile) call
  refine ⟨_, (Replay.fromLocal p).append (Replay.call edge), ⟨?_, ?_, edge.live, edge.stack.trans (congrArg (· - 8#64) shape.2.2.2.1)⟩, ?_⟩
  · rw [show (site.entry profile s).rip = _ from edge.pc, call.site]
    cases site <;> simp only [HashCall.offset, HashCall.displacement, HashCall.childOffset] <;> bv_omega
  · rw [show (site.entry profile s).mem.readSize .q ((site.entry profile s).regs.get .rsp) = _ from edge.returnWord,
      call.site, BitVec.add_assoc]
    cases site <;> rfl
  · simp only [List.length_append, List.length_cons, List.length_nil, p.event_count]

set_option maxRecDepth 8192 in
theorem HashCall.arguments_observed (site : HashCall) (s t : Cpu)
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    blockObservation site.arguments s = blockObservation site.arguments t := by
  cases site <;> simp (config := {decide := true}) [HashCall.arguments, initArgs, prefixArgs, messageArgs, finalArgs,
    blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, ls, lt, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Value.writeView, pc]

theorem HashCall.handoff_matched {profile base authA authB} (site : HashCall) (s t : Cpu)
    (setupA : MachineSeedAccess seedDecode (image profile).toList base authA s site.arguments)
    (setupB : MachineSeedAccess seedDecode (image profile).toList base authB t site.arguments)
    (callA : SeedCallPlacement (image profile).toList base authA (run site.arguments s) site.offset (site.displacement profile))
    (callB : SeedCallPlacement (image profile).toList base authB (run site.arguments t) site.offset (site.displacement profile))
    (sp : s.regs.get .rsp = t.regs.get .rsp) (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    ∃ events, Replay profile base authA s events (site.entry profile s) ∧
      Replay profile base authB t events (site.entry profile t) ∧
      Called profile base site s (site.entry profile s) ∧ Called profile base site t (site.entry profile t) ∧
      events.length = site.arguments.length + 1 := by
  have p := seedReplay_observed setupA
  have q := seedReplay_observed setupB
  have same := site.arguments_observed s t ls lt pc
  have shapeA := site.argument_effect s ls
  have shapeB := site.argument_effect t lt
  have stack : (run site.arguments s).regs.get .rsp = (run site.arguments t).regs.get .rsp :=
    shapeA.2.2.2.1.trans (sp.trans shapeB.2.2.2.1.symm)
  have a := seedCall_replays (image profile).toList base authA (run site.arguments s) site.offset
    (site.displacement profile) (by cases site <;> decide) (site.callDecoded profile) callA
  have b := seedCall_replays (image profile).toList base authB (run site.arguments t) site.offset
    (site.displacement profile) (by cases site <;> decide) (site.callDecoded profile) callB
  have edges : ([( (run site.arguments s).rip, seedCall (site.displacement profile),
      seedCallAccess (run site.arguments s))] : List Event) =
      [((run site.arguments t).rip, seedCall (site.displacement profile), seedCallAccess (run site.arguments t))] := by
    rw [callA.site, callB.site]
    simp only [seedCallAccess, stack]
  obtain ⟨_, _, fa, _⟩ := site.handoff s setupA callA
  obtain ⟨_, _, fb, _⟩ := site.handoff t setupB callB
  exact ⟨_, (Replay.fromLocal p).append (Replay.call a),
    (same.symm ▸ Replay.fromLocal q).append (edges.symm ▸ Replay.call b), fa, fb,
    by simp only [List.length_append, List.length_cons, List.length_nil, p.event_count]⟩

theorem HashCall.child_effect {profile base auth} (site : HashCall) (s : Cpu) (live : s.ms = none)
    (call : SeedCallPlacement (image profile).toList base auth (run site.arguments s) site.offset (site.displacement profile)) :
    let child := site.entry profile s
    child.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (site.offset + 5)) ∧
      child.regs.get .rdi = s.regs.get .rsp ∧ child.regs.get .rsi = site.argumentTwo s ∧
      (∀ r, r ≠ .rsp → r ≠ .rdi → r ≠ .rsi → child.regs.get r = s.regs.get r) := by
  have shape := site.argument_effect s live
  let setup := run site.arguments s
  have applyCall := Crypto.HMACSHA256.X86_64.direct_call setup (site.displacement profile) call.live call.canonical
  have link : setup.rip + 5#64 = base + BitVec.ofNat 64 (site.offset + 5) := by
    rw [show setup.rip = _ from call.site, BitVec.add_assoc]
    cases site <;> rfl
  unfold HashCall.entry
  rw [show X86.step (seedCall (site.displacement profile)) setup = _ from applyCall]
  simp only [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem, Value.trunc_q]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show setup.mem = _ from shape.2.2.1, show setup.regs.get .rsp = _ from shape.2.2.2.1, link]
    rfl
  · rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)]
    exact shape.2.2.2.2.1
  · rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)]
    exact shape.2.2.2.2.2.1
  · intro r rs rd rsi
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm rs)]
    exact shape.2.2.2.2.2.2 r rd rsi

end Crypto.Ed25519.Hash.X86_64
