import Proofs.KzgProofImpl.X86Rewind
import Proofs.KzgProofImpl.Headers
import Proofs.KzgBlobToKzgCommitment.X86Arguments

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.ProofImpl.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect store_immediate_effect storeImmediate execute_append)
open Crypto.Kzg.Challenge.X86_64 (lea_q)

theorem hitArgs_effect (s : Cpu) (live : s.ms = none) :
    let u := execute hitArgs s
    u.regs.get .rdi = s.regs.get .r13 + (index s <<< 5) ∧
    u.regs.get .rsi = s.regs.get .rbp ∧
    u.regs.get .rdx = s.regs.get .r15 ∧
    u.regs.get .rcx = s.regs.get .r13 + 655360#64 ∧
    u.regs.get .r8 = s.regs.get .r13 + (index s <<< 5) + 524288#64 ∧
    u.rip = s.rip + 41#64 ∧
    u.mem = s.mem.writeSize .q (s.regs.get .r13 + 655360#64) 393216#64 ∧
    u.regs.get .rsp = s.regs.get .rsp ∧
    u.ms = none ∧
    u.regs.get .rbx = s.regs.get .rbx ∧
    u.regs.get .rbp = s.regs.get .rbp ∧
    u.regs.get .r12 = s.regs.get .r12 ∧
    u.regs.get .r13 = s.regs.get .r13 ∧
    u.regs.get .r14 = s.regs.get .r14 ∧
    u.regs.get .r15 = s.regs.get .r15 := by
  rw [hitArgs_bytes]
  have instr : hitArgsOps = (hitArgsOps.take 4) ++ [move .rsi .rbp,move .rdx .r15,
      ⟨.lea .q .rcx {base := some .r13,disp := 655360},7⟩,storeImmediate .rcx 0 393216 7] := by rfl
  rw [instr]
  have fullMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [hitArgsOps,List.take,List.cons_append,List.nil_append,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ live rfl,
    step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
    step_lea .q .r8 _ (by exact live) rfl,step_lea .q .rdi _ (by exact live) rfl,
    move_effect _ .rsi .rbp (by exact live),move_effect _ .rdx .r15 (by exact live),
    lea_q _ .rcx .r13 _ _ (by exact live),store_immediate_effect _ .rcx 0 393216 7 (by exact live)]
  simp (config := {decide := true}) [index,counter,Cpu.getReg,Cpu.readMem,Flags.shiftCount,Value.writeView,
    Value.trunc,Size.mask,fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_ne,fromReg,Ea.addr]
  all_goals rfl

end Crypto.Kzg.ProofImpl.X86_64
