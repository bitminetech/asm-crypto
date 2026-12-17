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

theorem header_effect (s : Cpu) (live : s.ms = none) :
    let u := execute header s
    u.regs.get .rdi = s.regs.get .rdi ∧
    u.regs.get .rsi = s.regs.get .rsi ∧
    u.regs.get .rdx = s.regs.get .rdx ∧
    u.regs.get .rcx = s.regs.get .rcx ∧
    u.rip = s.rip + 7#64 ∧
    u.mem = s.mem.writeSize .q (s.regs.get .rdx) 393216#64 ∧
    u.regs.get .rsp = s.regs.get .rsp ∧
    u.ms = none ∧
    u.regs.get .rbx = s.regs.get .rbx ∧
    u.regs.get .rbp = s.regs.get .rbp ∧
    u.regs.get .r12 = s.regs.get .r12 ∧
    u.regs.get .r13 = s.regs.get .r13 ∧
    u.regs.get .r14 = s.regs.get .r14 ∧
    u.regs.get .r15 = s.regs.get .r15 := by
  have eq : header = [storeImmediate .rdx 0 393216 7] := by decide +kernel
  simp only [eq,execute,List.foldl_cons,List.foldl_nil,store_immediate_effect s _ _ _ _ live]
  simp [live]

end Crypto.Kzg.ProofImpl.X86_64
