import Proofs.KzgFk20.X86Public
import Proofs.KzgFk20.Padding

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86
open Crypto.Kzg.Challenge.X86_64 (lea_q store_reg_q)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)

def copyWord (off : Val) (len : Nat) : List Instr :=
  [loadWord .rax .rcx off len,⟨.mov .q (.mem {base := some .rdx,disp := off}) (.reg .rax),len⟩]

def zeroWord : List Instr :=
  [⟨.mov .q (.mem {base := some .rcx}) (.reg .rax),3⟩,⟨.lea .q .rcx {base := some .rcx,disp := 8},4⟩]

def firstAxis := padOps.take 4
def secondAxis := (padOps.drop 16).take 2
def lastAxis := (padOps.drop 30).take 2
def copyField := copyWord 0 3 ++ copyWord 8 4 ++ copyWord 16 4 ++ copyWord 24 4 ++ copyWord 32 4 ++ copyWord 40 4
theorem pad_split : pad =
    firstAxis ++ copyField ++ secondAxis ++ copyField ++
    lastAxis ++ zeroWord ++ zeroWord ++ zeroWord ++ zeroWord ++ zeroWord ++ zeroWord := by decide +kernel

theorem copyWord_effect (s : Cpu) (off : Val) (len : Nat) (live : s.ms = none) :
    execute (copyWord off len) s =
      {s with regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rcx + off)),
              rip := s.rip + BitVec.ofNat 64 (len+len),
              mem := s.mem.writeSize .q (s.regs.get .rdx + off) (s.mem.readSize .q (s.regs.get .rcx + off))} := by
  simp only [copyWord,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,store_reg_q _ _ _ _ _ (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne,BitVec.ofNat_add,BitVec.add_assoc]

theorem zeroWord_effect (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rax = 0) :
    execute zeroWord s =
      {s with regs := s.regs.set .rcx (s.regs.get .rcx + 8), rip := s.rip + 7#64,
              mem := s.mem.writeSize .q (s.regs.get .rcx) 0} := by
  simp only [zeroWord,execute,List.foldl_cons,List.foldl_nil]
  rw [store_reg_q _ .rcx .rax 0 3 live,lea_q _ _ _ _ _ (by exact live)]
  simp [zero,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.Fk20.X86_64
