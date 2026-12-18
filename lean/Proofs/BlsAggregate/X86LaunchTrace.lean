import Proofs.BlsAggregate.X86Gate
import Proofs.BlsAggregate.X86Launch
namespace Crypto.BlsAggregate.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 3400000
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)

open Crypto.Poly1305.X86_64 (move leaWord move_effect lea_word_effect)

theorem gate_events (s t : Cpu) (live : s.ms = none) (alive : t.ms = none) (pc : s.rip = t.rip) :
    parentTrace gate s = parentTrace gate t := by
  rw [gate_bytes]
  simp only [parentTrace,parse_test s live,parse_test t alive,parseTested,pc]
  rfl

theorem parse_public (s t : Cpu) (live : s.ms = none) (alive : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    parseTrace s = parseTrace t ∧ (parseTrace s).length = 3 := by
  have ls := parseArgs_effect s live
  have lt := parseArgs_effect t alive
  have eq : (execute parseArgs s).rip = (execute parseArgs t).rip ∧
      (execute parseArgs s).regs.get .rsp = (execute parseArgs t).regs.get .rsp := by
    obtain ⟨_,_,_,_,_,_,_,_,a,b,_⟩ := ls
    obtain ⟨_,_,_,_,_,_,_,_,c,d,_⟩ := lt
    rw [a,b,c,d,sp,pc];exact ⟨rfl,rfl⟩
  unfold parseTrace Child.events
  rw [eq.1,eq.2,parseArgs_bytes]
  simp only [parentTrace,move_effect,live,alive,pc]
  exact ⟨rfl,rfl⟩

theorem add_public (s t : Cpu) (live : s.ms = none) (alive : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    addTrace s = addTrace t ∧ (addTrace s).length = 4 := by
  have ls := addArgs_effect s live
  have lt := addArgs_effect t alive
  have eq : (execute addArgs s).rip = (execute addArgs t).rip ∧
      (execute addArgs s).regs.get .rsp = (execute addArgs t).regs.get .rsp := by
    obtain ⟨_,_,_,_,_,_,_,_,_,a,b,_⟩ := ls
    obtain ⟨_,_,_,_,_,_,_,_,_,c,d,_⟩ := lt
    rw [a,b,c,d,sp,pc];exact ⟨rfl,rfl⟩
  unfold addTrace Child.events
  rw [eq.1,eq.2,addArgs_bytes]
  simp only [parentTrace,lea_word_effect,live,alive,pc]
  exact ⟨rfl,rfl⟩

theorem compress_public (s t : Cpu) (live : s.ms = none) (alive : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    compressTrace s = compressTrace t ∧ (compressTrace s).length = 3 := by
  have ls := compressArgs_effect s live
  have lt := compressArgs_effect t alive
  have eq : (execute compressArgs s).rip = (execute compressArgs t).rip ∧
      (execute compressArgs s).regs.get .rsp = (execute compressArgs t).regs.get .rsp := by
    obtain ⟨_,_,_,_,_,_,_,_,a,b,_⟩ := ls
    obtain ⟨_,_,_,_,_,_,_,_,c,d,_⟩ := lt
    rw [a,b,c,d,sp,pc];exact ⟨rfl,rfl⟩
  unfold compressTrace Child.events
  rw [eq.1,eq.2,compressArgs_bytes]
  simp only [parentTrace,lea_word_effect,live,alive,pc]
  exact ⟨rfl,rfl⟩

#print axioms gate_events
#print axioms parse_public
#print axioms add_public
#print axioms compress_public

end Crypto.BlsAggregate.X86_64
