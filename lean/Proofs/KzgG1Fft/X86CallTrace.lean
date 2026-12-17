import Proofs.KzgG1Fft.X86Calls
import Proofs.KzgG1Fft.X86CopyWord
import Proofs.KzgG1Fft.X86Indices

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
variable {s t : X86.Cpu}

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt parentTrace)
open Crypto.X86_64 (Event)
open Crypto.Poly1305.X86_64 (step_add_operand)

def prepared (adx : Bool) (k : Site) (s : Cpu) := execute (arguments adx k) s

def callEvents (adx : Bool) (k : Site) (s : Cpu) : List Event :=
  parentTrace (arguments adx k) s ++ [((prepared adx k s).rip,callAt (site k) (delta adx k),
    [⟨true,(prepared adx k s).regs.get .rsp - 8#64,8⟩])]

theorem call_public (adx : Bool) (k : Site) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    callEvents adx k s = callEvents adx k t ∧ (callEvents adx k s).length ≤ 7 := by
  have control : (prepared adx k s).rip = (prepared adx k t).rip :=
    (prepare_effect adx k s ls).2.2.2.1.trans (by rw [pc];exact (prepare_effect adx k t lt).2.2.2.1.symm)
  have stack : (prepared adx k s).regs.get .rsp = (prepared adx k t).regs.get .rsp :=
    (prepare_effect adx k s ls).2.2.2.2.1.trans (sp.trans (prepare_effect adx k t lt).2.2.2.2.1.symm)
  rw [callEvents,callEvents,control,stack]
  cases k <;> simp (config := {decide := true}) (disch := first | rfl | decide | exact ls | exact lt) [arguments,productArgs_bytes,productArgsOps,diffArgs_bytes,diffArgsOps,sumArgs_bytes,sumArgsOps,negArgs_bytes,negArgsOps,
    parentTrace,pc,sp,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,step_add_reg_reg,step_mov_reg_mem,step_shift_reg_nonzero,step_mov_reg_reg,step_lea,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes]
  all_goals repeat first | rfl | constructor

end Crypto.Kzg.G1Fft.X86_64
