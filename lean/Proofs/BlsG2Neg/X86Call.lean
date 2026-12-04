import Proofs.BlsG2Neg.X86Code
import Proofs.X86_64.FieldReplay

namespace Crypto.BlsG2Neg.X86_64

open X86
open Crypto.X86_64.FieldReplay (loaded fetch fetch_loaded decodeAt)

abbrev wrapperDecoder := Crypto.X25519.Add.X86_64.decodeChunk

def calleeBase (base : Val) : Val := base + BitVec.ofInt 64 x86Fp2NegDelta
def resume (base : Val) : Val := base + BitVec.ofNat 64 (x86CallOffset + 5)
def callPC (base : Val) : Val := base + BitVec.ofNat 64 x86CallOffset

set_option maxRecDepth 8192 in
theorem call_decodes : decodeAt wrapperDecoder x86Instructions x86CallOffset = some call := by
  decide +kernel

theorem callee_address (base : Val) :
    callPC base + 5#64 + BitVec.ofInt 64 (x86Fp2NegDelta - (x86CallOffset + 5)) = calleeBase base := by
  rw [callPC, calleeBase, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem resume_pc (base : Val) : callPC base + 5#64 = resume base := by
  unfold callPC resume
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem fetched_call {base : Val} (s : Cpu) (pc : s.rip = callPC base) (live : s.ms = none)
    (image : loaded x86Instructions base s) (target : canonical (calleeBase base) = true) :
    fetch wrapperDecoder x86Instructions base s = some call ∧
      step call s = {s with
        mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume base)
        regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
        rip := calleeBase base} := by
  refine ⟨fetch_loaded image pc (by decide) call_decodes, ?_⟩
  have address : s.rip + 5#64 + BitVec.ofInt 64 (x86Fp2NegDelta - (x86CallOffset + 5)) = calleeBase base :=
    congrArg (fun ip => ip + 5#64 + BitVec.ofInt 64 (x86Fp2NegDelta - (x86CallOffset + 5))) pc |>.trans
      (callee_address base)
  unfold call
  rw [step_call_rel _ live (by rw [address]; exact target), address, pc, resume_pc]
  rfl

end Crypto.BlsG2Neg.X86_64
