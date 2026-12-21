import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.Challenge.X86_64 (move_imm_d)
open VerifyBlobKzgProofBatch.X86_64.LinearArgs (store arrange prepared)
open Crypto.Poly1305.X86_64 (execute_append)
open VerifyBlobKzgProofBatch.X86_64.Calculate (move shift add_step)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ store_effect)
open Crypto.Kzg.Challenge.X86_64 (move_q)
open private scale_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs

def args (k : Linear) (s : Cpu) := execute (code k) s

theorem backStable (s : Cpu) (live : s.ms = none) :
    Arrays.Keep s (execute (store ++ arrange) s) := by
  simp only [execute,store,arrange,move,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]
  rw [store_effect _ _ _ _ _ live,scale_step _ .rcx _ (by exact live) (by decide),
    add_step _ .rcx _ _ (by exact live) rfl,store_effect _ _ _ _ _ (by exact live)]
  simp (disch := exact live) only [lea_word_effect,move_q]
  simp (config := {decide := true}) [Arrays.Keep,Regs.get_set_ne,Cpu.readOperand,Value.trunc_q,
    Flags.shiftCount,live]

theorem effect (k : Linear) (s : Cpu) (live : s.ms = none) :
    let t := args k s
    Arrays.Keep s t ∧ t.rip = s.rip + (bytes k + 37#64) ∧
    t.regs.get .rdi = points s k ∧ t.regs.get .rsi = scalars s k ∧
    t.regs.get .rdx = word s 80 ∧ t.regs.get .rcx = word s 80 + 8#64 ∧
    t.regs.get .r8 = dest s k ∧
    t.mem = (s.mem.writeSize .q (word s 80) (count s k)).writeSize .q
      (word s 80 + 8#64) (37160#64 + (count s k <<< 5)) := by
  obtain ⟨keep,loc,d,p,a,n,buf,mem⟩ := fetched k s live
  have active := keep.2.2.2.2.2.2.2.trans live
  obtain ⟨r0,r1,r2,r3,r4,ret,_,_,stores⟩ := prepared (execute (fetch k) s) active
  rw [args,code,List.append_assoc,execute_append]
  refine ⟨keep.trans (backStable _ active),?_,r0.trans p,r1.trans a,r2.trans buf,
    r3.trans (congrArg (· + 8#64) buf),r4.trans d,?_⟩
  · rw [ret,loc,BitVec.add_assoc]
  · rw [stores,mem,buf,n]

#print axioms backStable
#print axioms effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
