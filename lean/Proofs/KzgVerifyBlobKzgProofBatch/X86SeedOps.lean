import Proofs.KzgVerifyBlobKzgProofBatch.X86HeaderFirst
import Proofs.KzgFrPow.X86SetupMemory
import Proofs.KzgVerifyBlobKzgProofBatch.X86SeedGate

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 52000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Seed
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.FrInverse.X86_64 (copyOne)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

def literal (base : Address) := base + 11784#64
def selectOps : List Instr := [loadWord .rsi .rsp 32 5,
  ⟨.lea .q .rcx {ripRel := true,disp := 0x2b37},7⟩,⟨.lea .q .rdx {base := some .rsi},3⟩]
def reset : List Instr := [⟨.mov .q (.mem (fromReg .rsp 80)) (.imm 1),9⟩]
def ops := selectOps ++ copyOne ++ reset

theorem placed (adx : Bool) {p : Placement} (profile : p ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx p) 709 ops = true := by
  have all : (Calls.profiles adx).all (fun q =>
    Block.checkSequence (Calls.bytes adx q) 709 ops) = true := by cases adx <;> decide +kernel
  exact List.all_eq_true.mp all _ profile

theorem selected (s : Cpu) (base : Address) (pc : s.rip = base + 709#64) (live : s.ms = none) :
    let t := execute selectOps s
    t.regs.get .rcx = literal base ∧ t.regs.get .rdx = s.mem.readSize .q (s.regs.get .rsp+32#64) ∧
    t.rip = base + 724#64 ∧ t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none := by
  simp only [execute,selectOps,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live]
  simp (disch := first | exact live | rfl) only [step_lea]
  simp (config := {decide := true}) [Value.writeView_q,Regs.get_set_ne,
    Regs.get_set_same,Ea.offset,pc,live,literal,BitVec.add_assoc]

theorem reset_effect (s : Cpu) (live : s.ms = none) :
    let t := execute reset s
    t.mem = s.mem.writeSize .q (s.regs.get .rsp + 80#64) 1#64 ∧ t.regs = s.regs ∧
    t.rip = s.rip + 9#64 ∧ t.ms = none := by
  simp (disch := exact live) [reset,fromReg,execute,store_imm_q,live]

#print axioms placed
#print axioms selected
#print axioms reset_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Seed
