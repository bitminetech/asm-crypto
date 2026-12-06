import Proofs.Ed25519PublicKey.X86EncodeCallPublicTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64 (blockObservation seedReplay_matched)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

private def outputLoad (r : GPR) (off : Val) : Instr := ⟨.mov .q (.reg r) (atBase .rsp off), 5⟩
private def outputStore (off : Val) (length : Nat) : Instr := ⟨.mov .q (atBase .rbx off) (.reg .rax), length⟩
private def signMove : Instr := ⟨.shift .shl .q (.reg .rcx) (.imm8 63#8), 4⟩
private def signMerge : Instr := ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩

def finishEvents (pc sp dst : Val) : List Event :=
  [(pc, outputLoad .rcx 32, [⟨false, sp + 32#64, 8⟩]), (pc + 5#64, signMove, []),
   (pc + 9#64, outputLoad .rax 88, [⟨false, sp + 88#64, 8⟩]), (pc + 14#64, signMerge, []),
   (pc + 17#64, outputStore 24 4, [⟨true, dst + 24#64, 8⟩]),
   (pc + 21#64, outputLoad .rax 64, [⟨false, sp + 64#64, 8⟩]),
   (pc + 26#64, outputStore 0 3, [⟨true, dst, 8⟩]),
   (pc + 29#64, outputLoad .rax 72, [⟨false, sp + 72#64, 8⟩]),
   (pc + 34#64, outputStore 8 4, [⟨true, dst + 8#64, 8⟩]),
   (pc + 38#64, outputLoad .rax 80, [⟨false, sp + 80#64, 8⟩]),
   (pc + 43#64, outputStore 16 4, [⟨true, dst + 16#64, 8⟩])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem finish_observed (s : Cpu) (live : s.ms = none) :
    blockObservation encodeFinishCode s = finishEvents s.rip (s.regs.get .rsp) (s.regs.get .rbx) := by
  have shape : encodeFinishCode = [outputLoad .rcx 32, signMove, outputLoad .rax 88, signMerge,
    outputStore 24 4, outputLoad .rax 64, outputStore 0 3, outputLoad .rax 72, outputStore 8 4,
    outputLoad .rax 80, outputStore 16 4] := rfl
  rw [shape]
  simp (config := {decide := true}) [finishEvents, outputLoad, outputStore, signMove, signMerge, atBase,
    blockObservation, localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Cpu.setFlags, Flags.shiftCount, Ea.addr, Ea.offset, Value.writeView, Value.trunc_q, Regs.get_set_ne,
    BitVec.add_assoc]

structure EncodeFinishPublicMatch (base : Val) (s t : Cpu) : Prop where
  pc : (encodeFrozenY base s).rip = (encodeFrozenY base t).rip
  sp : (encodeFrozenY base s).regs.get .rsp = (encodeFrozenY base t).regs.get .rsp
  dst : (encodeFrozenY base s).regs.get .rbx = (encodeFrozenY base t).regs.get .rbx
  retPC : (encodeStored base s).rip = (encodeStored base t).rip
  retSP : (encodeStored base s).regs.get .rsp = (encodeStored base t).regs.get .rsp

private theorem access_live {base auth s i tail} (p : EncodeAccess base auth s (i :: tail)) :
    s.ms = none := by cases p with | next first _ => exact first.live

set_option maxRecDepth 8192 in
theorem encodeOutput_linkedTracePublic_count {windows base a b s t}
    (ps : EncodePlacement (imageBase windows base .pointEncode) a s)
    (pt : EncodePlacement (imageBase windows base .pointEncode) b t)
    (same : EncodeFinishPublicMatch (imageBase windows base .pointEncode) s t) :
    ∃ events, LinkedReplay windows base a (encodeFrozenY (imageBase windows base .pointEncode) s) events
      (encodeReturned (imageBase windows base .pointEncode) s) ∧
      LinkedReplay windows base b (encodeFrozenY (imageBase windows base .pointEncode) t) events
      (encodeReturned (imageBase windows base .pointEncode) t) ∧ events.length ≤ 128 := by
  have finish : blockObservation encodeFinishCode (encodeFrozenY (imageBase windows base .pointEncode) s) =
      blockObservation encodeFinishCode (encodeFrozenY (imageBase windows base .pointEncode) t) := by
    rw [finish_observed _ (access_live ps.output), finish_observed _ (access_live pt.output),
      same.pc, same.sp, same.dst]
  obtain ⟨_, outS, outT⟩ := seedReplay_matched ps.output pt.output finish
  have ret : blockObservation encodeRestore (encodeStored (imageBase windows base .pointEncode) s) =
      blockObservation encodeRestore (encodeStored (imageBase windows base .pointEncode) t) := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact callerReturn_tracePublic 104 4 same.retPC same.retSP (access_live ps.restore) (access_live pt.restore)
  obtain ⟨_, retS, retT⟩ := seedReplay_matched ps.restore pt.restore ret
  exact ⟨_, (LinkedReplay.fromScalar (routine := .pointEncode) (fun _ => rfl) outS).append
    (LinkedReplay.fromScalar (routine := .pointEncode) (fun _ => rfl) retS),
    (LinkedReplay.fromScalar (routine := .pointEncode) (fun _ => rfl) outT).append
      (LinkedReplay.fromScalar (routine := .pointEncode) (fun _ => rfl) retT),
    by simp only [List.length_append, outS.event_count, retS.event_count]; decide +kernel⟩

set_option maxRecDepth 8192 in
theorem encodeOutput_linkedTracePublic {windows base a b s t}
    (ps : EncodePlacement (imageBase windows base .pointEncode) a s)
    (pt : EncodePlacement (imageBase windows base .pointEncode) b t)
    (same : EncodeFinishPublicMatch (imageBase windows base .pointEncode) s t) :
    ∃ events, LinkedReplay windows base a (encodeFrozenY (imageBase windows base .pointEncode) s) events
      (encodeReturned (imageBase windows base .pointEncode) s) ∧
      LinkedReplay windows base b (encodeFrozenY (imageBase windows base .pointEncode) t) events
      (encodeReturned (imageBase windows base .pointEncode) t) := by
  obtain ⟨events, ps', pt', _⟩ := encodeOutput_linkedTracePublic_count ps pt same
  exact ⟨events, ps', pt'⟩

end Crypto.Ed25519.PublicKey.X86_64
