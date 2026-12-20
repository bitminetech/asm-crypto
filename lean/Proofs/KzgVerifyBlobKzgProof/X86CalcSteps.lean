import Proofs.KzgVerifyBlobKzgProof.X86CalcOps
import Proofs.KzgChallenge.X86Setup

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Wrapper.Follow

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction restoreSlot restoreEvents
  rangeEvents releaseFrame release_step pop_step)

open Crypto.BlsG1Uncompress.X86_64 (DataGrants)

open Crypto.BlsG1Uncompress.X86_64 (grants_from_events)


open Crypto.Kzg.Challenge.X86_64 (move_q)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.BlsXmd.X86_64 (record record_data)


open Crypto.BlsAggregate.X86_64 (parse_test parseTested)


open Crypto.Poly1305.X86_64 (leaWord lea_word_effect step_add_operand)


open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

def arranged (c : Calculation) (s : Cpu) : Cpu := match c with
  | .challenge => {s with
      regs := (((s.regs.set .rcx (s.regs.get .r14 + 131360#64)).set .rdi
        (s.regs.get .rbp)).set .rsi (s.regs.get .r12)).set .rdx (s.regs.get .r14 + 138240#64)
      mem := s.mem.writeSize .q (s.regs.get .r14 + 138240#64) 131240#64
      rip := s.rip + 27#64}
  | .evaluate => {s with
      regs := (((s.regs.set .rcx (s.regs.get .r14 + 131392#64)).set .rsi
        (s.regs.get .r14)).set .rdi (s.regs.get .r14 + 131360#64)).set .rdx (s.regs.get .r14 + 138240#64)
      mem := s.mem.writeSize .q (s.regs.get .r14 + 138240#64) 393216#64
      rip := s.rip + 31#64}

theorem calc_effect (c : Calculation) (s : Cpu) (live : s.ms = none) :
    execute (calcOps c) s = arranged c s := by
  cases c <;> simp (disch := exact live) only [calcOps,execute,List.foldl_cons,List.foldl_nil,
    lea_word_effect,move_q]
  · rw [store_imm_q _ .rdx 0 131240 7 (by exact live)]
    simp (config := {decide := true}) [arranged,Regs.get_set_ne,BitVec.add_assoc]
  · rw [store_imm_q _ .rdx 0 393216 7 (by exact live)]
    simp (config := {decide := true}) [arranged,Regs.get_set_ne,BitVec.add_assoc]

#print axioms calc_effect

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Wrapper.Follow
