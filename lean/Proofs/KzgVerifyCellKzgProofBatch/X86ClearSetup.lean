import Proofs.KzgVerifyCellKzgProofBatch.X86ClearOps

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear
open Blocks (Context Installed)
open Crypto.Baseline (Address)
open X86 Crypto.X86_64
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open private zero_rax from Proofs.KzgVerifyCellKzgProofBatch.X86KeyCompare

variable {c : Context} {s t : Cpu} {q : Address} {n : Nat}

open Crypto.Kzg.CellChallenge.X86_64 (observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)

def setup (s : Cpu) := execute (code .setup) s

theorem setup_effect (s : Cpu) (live : s.ms = none) :
    Arrays.Keep s (setup s) ∧ (setup s).mem = s.mem ∧ (setup s).rip = s.rip + 16#64 ∧
    (setup s).regs.get .rdi = Combination.word s 48 ∧
    (setup s).regs.get .rcx = Combination.word s 88 <<< 5 ∧ (setup s).regs.get .rax = 0 ∧
    (setup s).flags.df = s.flags.df := by
  simp only [setup,code,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | decide | rfl) only [load_word_effect,step_shift_reg_nonzero,zero_rax]
  simp (config := {decide := true}) [Arrays.Keep,Combination.word,Regs.get_set_ne,Flags.logic,
    Flags.fromResult,Cpu.getReg,Value.trunc_q,Value.writeView_q,Flags.shiftCount,BitVec.add_assoc,live]
  rfl

theorem setup_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Native.eventsFor (code .setup) s = Native.eventsFor (code .setup) t := by
  simp only [code,Native.eventsFor]
  simp (disch := first | exact ls | exact lt | decide | rfl) only [
    load_word_effect,step_shift_reg_nonzero]
  simp (config := {decide := true}) [Native.data,observes,localAccesses,dataAccesses,operandAccess,
    loadWord,Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,pc,sp]

#print axioms setup_effect
#print axioms setup_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear
