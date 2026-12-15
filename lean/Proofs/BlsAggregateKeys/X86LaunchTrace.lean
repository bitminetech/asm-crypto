import Proofs.BlsAggregateKeys.X86Launch
namespace Crypto.BlsAggregateKeys.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 3400000
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

open Crypto.Poly1305.X86_64 (move leaWord move_effect lea_word_effect)
open Crypto.BlsG1Mul.Standard.X86_64 (observes_eq)

theorem gate_events (s t : Cpu) (live : s.ms = none) (alive : t.ms = none) (pc : s.rip = t.rip) :
    parentTrace gate s = parentTrace gate t := by
  rw [gate_bytes]
  simp only [parentTrace,key_test s live,key_test t alive,keyTested,pc]
  rfl

theorem validate_public (s t : Cpu) (live : s.ms = none) (alive : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    validateTrace s = validateTrace t ∧ (validateTrace s).length = 3 := by
  have ls := validateArgs_effect s live
  have lt := validateArgs_effect t alive
  have eq : (execute validateArgs s).rip = (execute validateArgs t).rip ∧
      (execute validateArgs s).regs.get .rsp = (execute validateArgs t).regs.get .rsp := by
    obtain ⟨_,_,_,_,_,_,a,b,_⟩ := ls
    obtain ⟨_,_,_,_,_,_,c,d,_⟩ := lt
    rw [a,b,c,d,sp,pc];exact ⟨rfl,rfl⟩
  unfold validateTrace Child.events
  rw [eq.1,eq.2,validateArgs_bytes]
  simp only [parentTrace,move_effect,lea_word_effect,live,alive,pc]
  exact ⟨rfl,rfl⟩

theorem add_public (s t : Cpu) (live : s.ms = none) (alive : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    addTrace s = addTrace t ∧ (addTrace s).length = 4 := by
  have ls := addArgs_effect s live
  have lt := addArgs_effect t alive
  have eq : (execute addArgs s).rip = (execute addArgs t).rip ∧
      (execute addArgs s).regs.get .rsp = (execute addArgs t).regs.get .rsp := by
    obtain ⟨_,_,_,_,_,_,_,a,b,_⟩ := ls
    obtain ⟨_,_,_,_,_,_,_,c,d,_⟩ := lt
    rw [a,b,c,d,sp,pc];exact ⟨rfl,rfl⟩
  unfold addTrace Child.events
  rw [eq.1,eq.2,addArgs_bytes]
  simp only [parentTrace,move_effect,lea_word_effect,live,alive,pc]
  exact ⟨rfl,rfl⟩

end Crypto.BlsAggregateKeys.X86_64
