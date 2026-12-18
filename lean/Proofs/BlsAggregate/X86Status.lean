import Proofs.BlsAggregate.X86Capture
import Proofs.BlsAggregate.X86Linked

namespace Crypto.BlsAggregate.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 3600000

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)

theorem empty_bytes : emptyList =
    [⟨.mov .d (.reg .rax) (.imm 9),5⟩,⟨.jmp (.rel 5),2⟩] := by decide +kernel

theorem empty_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 12#64) = true) :
    let t := execute emptyList s
    t.regs.get .rax = 9#64 ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem ∧
    t.ms = none ∧ t.rip = s.rip + 12#64 := by
  simp only [empty_bytes,execute,List.foldl_cons,List.foldl_nil]
  have site : s.rip + 5#64 + 2#64 + 5#64 = s.rip + 12#64 := by bv_omega
  rw [step_mov_reg_imm _ _ _ live,step_jmp_rel _ (by exact live) (by
    change canonical (s.rip + 5#64 + 2#64 + 5#64) = true
    rwa [site])]
  simp (config := {decide := true}) [Value.writeView,Value.trunc,Regs.get_set_same,
    Regs.get_set_ne,live]
  exact site

theorem empty_grants (a : Authority) (s : Cpu) : DataGrants a emptyList s := by
  rw [empty_bytes];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem empty_events (s : Cpu) (live : s.ms = none) :
    parentTrace emptyList s = [(s.rip,⟨.mov .d (.reg .rax) (.imm 9),5⟩,[]),
      (s.rip+5#64,⟨.jmp (.rel 5),2⟩,[])] := by
  simp only [empty_bytes,parentTrace,step_mov_reg_imm _ _ _ live]
  rfl

theorem success_bytes : success =
    [⟨.mov .d (.reg .rax) (.imm 0),5⟩,⟨.jmp (.rel 12),2⟩] := by decide +kernel

theorem success_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 19#64) = true) :
    let t := execute success s
    t.regs.get .rax = 0#64 ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem ∧
    t.ms = none ∧ t.rip = s.rip + 19#64 := by
  simp only [success_bytes,execute,List.foldl_cons,List.foldl_nil]
  have site : s.rip + 5#64 + 2#64 + 12#64 = s.rip + 19#64 := by bv_omega
  rw [step_mov_reg_imm _ _ _ live,step_jmp_rel _ (by exact live) (by
    change canonical (s.rip + 5#64 + 2#64 + 12#64) = true
    rwa [site])]
  simp (config := {decide := true}) [Value.writeView,Value.trunc,Regs.get_set_same,
    Regs.get_set_ne,live]
  exact site

theorem success_grants (a : Authority) (s : Cpu) : DataGrants a success s := by
  rw [success_bytes];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem success_events (s : Cpu) (live : s.ms = none) :
    parentTrace success s = [(s.rip,⟨.mov .d (.reg .rax) (.imm 0),5⟩,[]),
      (s.rip+5#64,⟨.jmp (.rel 12),2⟩,[])] := by
  simp only [success_bytes,parentTrace,step_mov_reg_imm _ _ _ live]
  rfl

theorem invalid_bytes : invalidSignature =
    [⟨.mov .d (.reg .rax) (.imm 8),5⟩] := by decide +kernel

theorem invalid_effect (s : Cpu) (live : s.ms = none) :
    let t := execute invalidSignature s
    t.regs.get .rax = 8#64 ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem ∧
    t.ms = none ∧ t.rip = s.rip + 5#64 := by
  simp only [invalid_bytes,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm _ _ _ live]
  simp (config := {decide := true}) [Value.writeView,Value.trunc,Regs.get_set_same,
    Regs.get_set_ne,live]

theorem invalid_grants (a : Authority) (s : Cpu) : DataGrants a invalidSignature s := by
  rw [invalid_bytes];exact ⟨⟨[],rfl,by simp⟩,trivial⟩

theorem invalid_events (s : Cpu) :
    parentTrace invalidSignature s = [(s.rip,⟨.mov .d (.reg .rax) (.imm 8),5⟩,[])] := by
  simp only [invalid_bytes,parentTrace]
  rfl

#print axioms empty_bytes
#print axioms empty_effect
#print axioms empty_grants
#print axioms empty_events
#print axioms success_bytes
#print axioms success_effect
#print axioms success_grants
#print axioms success_events
#print axioms invalid_bytes
#print axioms invalid_effect
#print axioms invalid_grants
#print axioms invalid_events

end Crypto.BlsAggregate.X86_64
