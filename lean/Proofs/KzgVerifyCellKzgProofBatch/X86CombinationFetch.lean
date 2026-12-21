import Proofs.KzgVerifyCellKzgProofBatch.LinearSpace
import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.Challenge.X86_64 (move_imm_d)
open VerifyBlobKzgProofBatch.X86_64.LinearArgs (store arrange prepared)

def word (s : Cpu) (i : BitVec 64) := s.mem.readSize .q (s.regs.get .rsp + i)

def points (s : Cpu) : Linear → BitVec 64
  | .proofs | .scaled => word s 24
  | .commitments => word s 16
  | .interpolant => s.regs.get .rbx + 589824#64

def scalars (s : Cpu) : Linear → BitVec 64
  | .proofs => word s 40
  | .commitments => word s 48
  | .interpolant => s.regs.get .r15 + 262240#64
  | .scaled => word s 64

def dest (s : Cpu) (k : Linear) :=
  s.regs.get .r15 + BitVec.ofNat 64 k.result

def count (s : Cpu) : Linear → BitVec 64
  | .proofs | .scaled => word s 112
  | .commitments => word s 88
  | .interpolant => 64

def bytes : Linear → BitVec 64
  | .interpolant => 31
  | _ => 27

theorem fetched (k : Linear) (s : Cpu) (live : s.ms = none) :
    let t := execute (fetch k) s
    Arrays.Keep s t ∧ t.rip = s.rip + bytes k ∧
    t.regs.get .rdi = dest s k ∧ t.regs.get .rsi = points s k ∧
    t.regs.get .rdx = scalars s k ∧ t.regs.get .rcx = count s k ∧
    t.regs.get .r8 = word s 80 ∧
    t.mem = s.mem := by
  cases k <;> simp only [execute,fetch,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]
  all_goals simp (disch := exact live) only [load_word_effect,lea_word_effect,move_imm_d]
  all_goals simp (config := {decide := true}) [Arrays.Keep,points,scalars,word,dest,count,bytes,
    Regs.get_set_ne,BitVec.add_assoc,live]

#print axioms fetched
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
