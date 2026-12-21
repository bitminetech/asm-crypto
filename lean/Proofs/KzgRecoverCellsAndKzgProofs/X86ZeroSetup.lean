import Proofs.KzgRecoverCellsAndKzgProofs.X86ZeroInit
import Proofs.KzgVerifyCellKzgProofBatch.X86KeyCompare

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Clear
open Blocks (Context Installed)
open Crypto.Baseline (Address)
open X86 Crypto.X86_64
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)
open private zero_rax from Proofs.KzgVerifyCellKzgProofBatch.X86KeyCompare

variable {c : Context} {s t : Cpu} {q : Address} {n : Nat}

open Crypto.Kzg.CellChallenge.X86_64 (observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)

def Site.delta (a : Site) : Address := BitVec.ofNat 64 (Arena.offset a.area)

def setup (a : Site) (s : Cpu) := execute (code a) s

theorem setup_effect (a : Site) (s : Cpu) (live : s.ms = none) :
    Transform.Keep s (setup a s) ∧ (setup a s).mem = s.mem ∧ (setup a s).rip = s.rip + 14#64 ∧
    (setup a s).regs.get .rdi = s.regs.get .r13 + a.delta ∧
    (setup a s).regs.get .rcx = 262144#64 ∧ (setup a s).regs.get .rax = 0 ∧
    (setup a s).flags.df = s.flags.df := by
  cases a <;> simp only [setup,code,execute,List.foldl_cons,List.foldl_nil]
  all_goals simp (disch := first | exact live | decide | rfl) only [lea_word_effect,step_mov_reg_imm,zero_rax]
  all_goals simp (config := {decide := true}) [Transform.Keep,Site.delta,Site.area,Arena.offset,Regs.get_set_ne,Flags.logic,
    Flags.fromResult,Value.trunc,Value.writeView,Size.mask,BitVec.add_assoc,live]

theorem setup_trace (a : Site) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) :
    Crypto.Kzg.CellChallenge.X86_64.eventsFor (code a) s = Crypto.Kzg.CellChallenge.X86_64.eventsFor (code a) t := by
  cases a <;> simp only [code,Crypto.Kzg.CellChallenge.X86_64.eventsFor]
  all_goals simp (disch := first | exact ls | exact lt | decide | rfl) only [lea_word_effect,step_mov_reg_imm]
  all_goals simp (config := {decide := true}) [observes,localAccesses,dataAccesses,operandAccess,
    leaWord,fromReg,pc]

#print axioms setup_effect
#print axioms setup_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Clear
