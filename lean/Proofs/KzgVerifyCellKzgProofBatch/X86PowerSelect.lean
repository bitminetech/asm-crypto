import Proofs.KzgVerifyCellKzgProofBatch.X86PowerEntry
import Proofs.KzgVerifyCellKzgProofBatch.PowerSeed
import Proofs.KzgVerifyBlobKzgProofBatch.X86SeedCopy

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.FrInverse.X86_64 (copyOne)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

def literal (base : Address) := base + 7416#64
def selectOps : List Instr := [loadWord .rsi .rsp 40 5,
  ⟨.lea .q .rcx {ripRel := true,disp := 6582},7⟩,⟨.lea .q .rdx {base := some .rsi},3⟩]
def reset : List Instr := [⟨.mov .q (.mem (fromReg .rsp 104)) (.imm 1),9⟩]

theorem composition : code .seed = selectOps ++ copyOne ++ reset := rfl

theorem selected (s : Cpu) (base : Address) (pc : s.rip = base + 822#64) (live : s.ms = none) :
    let t := execute selectOps s
    t.regs.get .rcx = literal base ∧ t.regs.get .rdx = s.mem.readSize .q (s.regs.get .rsp+40#64) ∧
    t.rip = base + 837#64 ∧ t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧ Arrays.Keep s t := by
  simp only [execute,selectOps,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live]
  simp (disch := first | exact live | rfl) only [step_lea]
  simp (config := {decide := true}) [Arrays.Keep,Value.writeView_q,Regs.get_set_ne,
    Regs.get_set_same,Ea.offset,pc,live,literal,BitVec.add_assoc]

theorem reset_effect (s : Cpu) (live : s.ms = none) :
    let t := execute reset s
    t.mem = s.mem.writeSize .q (s.regs.get .rsp + 104#64) 1#64 ∧ t.regs = s.regs ∧
    t.rip = s.rip + 9#64 ∧ t.ms = none := by
  simp (disch := exact live) [reset,fromReg,execute,store_imm_q,live]

#print axioms composition
#print axioms selected
#print axioms reset_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
