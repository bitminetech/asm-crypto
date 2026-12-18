import Proofs.BlsAggregate.X86StoreOne
import Proofs.BlsAggregate.X86Zero
import Proofs.Poly1305.X86AeadEffects

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
namespace Crypto.BlsAggregate.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (addReg add_reg_effect move move_effect leaWord lea_word_effect)

def firstSignature := addReg .r12 .rbx
def initCode := OneSite.infinityX.code ++ zeroCode .infinityX ++
  OneSite.infinityY.code ++ zeroCode .infinityYZ
def selectBuffers := [move .r14 .rsp, leaWord .r15 .rsp 576 8]

theorem setup_bytes : setup = firstSignature :: (initCode ++ selectBuffers) := by decide +kernel

theorem first_effect (s : Cpu) (live : s.ms = none) :
    let t := X86.step firstSignature s
    t.regs.get .r12 = s.regs.get .r12 + s.regs.get .rbx ∧ t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.rip = s.rip + 3#64 ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none := by
  rw [firstSignature,add_reg_effect _ _ _ live]
  simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,live]

theorem select_effect (s : Cpu) (live : s.ms = none) :
    let t := execute selectBuffers s
    t.regs.get .r14 = s.regs.get .rsp ∧ t.regs.get .r15 = s.regs.get .rsp + 576#64 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧ t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.rip = s.rip + 11#64 ∧ t.ms = none := by
  simp (config := {decide := true}) [selectBuffers,execute,move_effect,lea_word_effect,live,
    Regs.get_set_same,Regs.get_set_ne,BitVec.add_assoc]

#print axioms setup_bytes
#print axioms first_effect
#print axioms select_effect

end Crypto.BlsAggregate.X86_64
