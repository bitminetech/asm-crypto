import Proofs.BlsAggregateKeys.X86Entry
import Proofs.BlsAggregateKeys.X86TransferPath

namespace Crypto.BlsAggregateKeys.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 3600000

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.Poly1305.X86_64 (DataGrants)

theorem empty_bytes : emptyList =
    [⟨.mov .d (.reg .rax) (.imm 9),5⟩,⟨.jmp (.rel (-25)),2⟩] := by decide +kernel

theorem empty_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip - 18#64) = true) :
    let t := execute emptyList s
    t.regs.get .rax = 9#64 ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem ∧
    t.ms = none ∧ t.rip = s.rip - 18#64 := by
  simp only [empty_bytes,execute,List.foldl_cons,List.foldl_nil]
  have site : s.rip + 5#64 + 2#64 + (-25#64) = s.rip - 18#64 := by bv_omega
  rw [step_mov_reg_imm _ _ _ live,step_jmp_rel _ (by exact live) (by
    change canonical (s.rip + 5#64 + 2#64 + (-25#64)) = true
    rwa [site])]
  simp (config := {decide := true}) [Value.writeView,Value.trunc,Regs.get_set_same,
    Regs.get_set_ne,live,Cpu.setReg,Cpu.setRip]
  bv_omega

theorem empty_grants (a : Authority) (s : Cpu) : DataGrants a emptyList s := by
  rw [empty_bytes];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem empty_events (s : Cpu) (live : s.ms = none) :
    parentTrace emptyList s = [(s.rip,⟨.mov .d (.reg .rax) (.imm 9),5⟩,[]),
      (s.rip+5#64,⟨.jmp (.rel (-25)),2⟩,[])] := by
  simp only [empty_bytes,parentTrace,step_mov_reg_imm _ _ _ live]
  rfl

end Crypto.BlsAggregateKeys.X86_64
