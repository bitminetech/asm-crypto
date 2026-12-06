import Proofs.Ed25519PublicKey.X86PowerBoundaryTrace
import Proofs.Ed25519PublicKey.X86LinkedEncoding

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64 (blockObservation seedReplay_matched seedCall seedCallAccess)

private def moveFrom (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
private def addressFrom (dst src : GPR) (off : Val) (width : Nat) : Instr :=
  ⟨.lea .q dst {base := some src, disp := off}, width⟩

private def powerSetupArgs : List Instr :=
  [moveFrom .rbx .rdi, moveFrom .rbp .rsi, addressFrom .rdi .rbp 64 4,
    ⟨.lea .q .rsi {ripRel := true, disp := 2337#64}, 7⟩, moveFrom .rdx .rsp]
private def affineXArgs : List Instr :=
  [addressFrom .rdi .rsp 32 5, moveFrom .rsi .rbp, moveFrom .rdx .rsp]
private def affineYArgs : List Instr :=
  [addressFrom .rdi .rsp 64 5, addressFrom .rsi .rbp 32 4, moveFrom .rdx .rsp]
private def freezeArgs (off : Val) : List Instr :=
  [addressFrom .rdi .rsp off 5, addressFrom .rsi .rsp off 5]

private def encodeArgsEvents (call : EncodeCall) (pc : Val) : List Event :=
  match call with
  | .power => [(pc, powerSetupArgs[0]!, []), (pc + 3#64, powerSetupArgs[1]!, []),
      (pc + 6#64, powerSetupArgs[2]!, []), (pc + 10#64, powerSetupArgs[3]!, []), (pc + 17#64, powerSetupArgs[4]!, [])]
  | .affineX => [(pc, affineXArgs[0]!, []), (pc + 5#64, affineXArgs[1]!, []), (pc + 8#64, affineXArgs[2]!, [])]
  | .affineY => [(pc, affineYArgs[0]!, []), (pc + 5#64, affineYArgs[1]!, []), (pc + 9#64, affineYArgs[2]!, [])]
  | .freezeX => [(pc, (freezeArgs 32)[0]!, []), (pc + 5#64, (freezeArgs 32)[1]!, [])]
  | .freezeY => [(pc, (freezeArgs 64)[0]!, []), (pc + 5#64, (freezeArgs 64)[1]!, [])]

private def callArgs (call : EncodeCall) : List Instr :=
  match call with
  | .power => powerSetupArgs | .affineX => affineXArgs | .affineY => affineYArgs
  | .freezeX => freezeArgs 32 | .freezeY => freezeArgs 64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem callArgs_observed (call : EncodeCall) (s : Cpu) (live : s.ms = none) :
    blockObservation call.args s = encodeArgsEvents call s.rip := by
  have shape : call.args = callArgs call := by cases call <;> rfl
  rw [shape]
  cases call <;> simp [callArgs, encodeArgsEvents, powerSetupArgs, affineXArgs, affineYArgs, freezeArgs,
    moveFrom, addressFrom, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setRip, Cpu.setReg, Ea.addr, Ea.offset, BitVec.add_assoc]

private theorem argsLive {call : EncodeCall} {base auth s} (p : EncodeAccess base auth s call.args) : s.ms = none := by
  cases call <;> cases p with | next first _ => exact first.live

structure EncodeCallPublicMatch (call : EncodeCall) (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  callStack : (encodeCallReady call s).regs.get .rsp = (encodeCallReady call t).regs.get .rsp

set_option maxRecDepth 8192 in
theorem encodeCall_linkedTracePublic_count {windows base a b call s t}
    (ps : EncodeCallPlacement call (imageBase windows base .pointEncode) a s)
    (pt : EncodeCallPlacement call (imageBase windows base .pointEncode) b t)
    (same : EncodeCallPublicMatch call s t) :
    ∃ events, LinkedReplay windows base a s events (encodeCallEntry call s) ∧
      LinkedReplay windows base b t events (encodeCallEntry call t) ∧ events.length ≤ 32 := by
  have args : blockObservation call.args s = blockObservation call.args t := by
    rw [callArgs_observed call s (argsLive ps.args), callArgs_observed call t (argsLive pt.args), same.pc]
  obtain ⟨_, argsS, argsT⟩ := seedReplay_matched ps.args pt.args args
  have callS := linkedCall (routine := .pointEncode) (fun _ => rfl) (encodeCall_replays ps).direct
  have callT := linkedCall (routine := .pointEncode) (fun _ => rfl) (encodeCall_replays pt).direct
  have events : ([((encodeCallReady call s).rip, seedCall call.disp, seedCallAccess (encodeCallReady call s))] : List Event) =
      [((encodeCallReady call t).rip, seedCall call.disp, seedCallAccess (encodeCallReady call t))] := by
    rw [ps.direct.site, pt.direct.site, seedCallAccess, seedCallAccess, same.callStack]
  have frontS := LinkedReplay.fromScalar (routine := .pointEncode) (fun _ => rfl) argsS
  have frontT := LinkedReplay.fromScalar (routine := .pointEncode) (fun _ => rfl) argsT
  refine ⟨_, frontS.append callS, frontT.append (events.symm ▸ callT), ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil, argsS.event_count]
  cases call <;> decide +kernel

set_option maxRecDepth 8192 in
theorem encodeCall_linkedTracePublic {windows base a b call s t}
    (ps : EncodeCallPlacement call (imageBase windows base .pointEncode) a s)
    (pt : EncodeCallPlacement call (imageBase windows base .pointEncode) b t)
    (same : EncodeCallPublicMatch call s t) :
    ∃ events, LinkedReplay windows base a s events (encodeCallEntry call s) ∧
      LinkedReplay windows base b t events (encodeCallEntry call t) := by
  obtain ⟨events, ps', pt', _⟩ := encodeCall_linkedTracePublic_count ps pt same
  exact ⟨events, ps', pt'⟩

end Crypto.Ed25519.PublicKey.X86_64
