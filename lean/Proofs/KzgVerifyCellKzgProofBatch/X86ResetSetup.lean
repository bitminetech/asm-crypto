import Proofs.KzgVerifyCellKzgProofBatch.X86ResetLoop

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Reset
open Blocks (Context Installed)
open Crypto.Baseline (Address)
open X86 Crypto.X86_64
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)
open private zero_rax from Proofs.KzgVerifyCellKzgProofBatch.X86KeyCompare

variable {c : Context} {s t : Cpu} {q : Address} {n : Nat}

open Crypto.Kzg.CellChallenge.X86_64 (observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)

def setup (s : Cpu) := execute (code .setup) s

theorem setup_effect (s : Cpu) (live : s.ms = none) :
    Arrays.Keep s (setup s) ∧ (setup s).mem = s.mem ∧ (setup s).rip = s.rip + 14#64 ∧
    (setup s).regs.get .rdi = s.regs.get .r15 + 262240#64 ∧
    (setup s).regs.get .rcx = 2048#64 ∧ (setup s).regs.get .rax = 0 ∧
    (setup s).flags.df = s.flags.df := by
  simp only [setup,code,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | decide | rfl) only [lea_word_effect,step_mov_reg_imm,zero_rax]
  simp (config := {decide := true}) [Arrays.Keep,Regs.get_set_ne,Flags.logic,
    Flags.fromResult,Value.trunc,Value.writeView,Size.mask,BitVec.add_assoc,live]

theorem setup_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) :
    Native.eventsFor (code .setup) s = Native.eventsFor (code .setup) t := by
  simp only [code,Native.eventsFor]
  simp (disch := first | exact ls | exact lt | decide | rfl) only [lea_word_effect,step_mov_reg_imm]
  simp (config := {decide := true}) [Native.data,observes,localAccesses,dataAccesses,operandAccess,
    leaWord,fromReg,pc]

#print axioms setup_effect
#print axioms setup_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Reset
