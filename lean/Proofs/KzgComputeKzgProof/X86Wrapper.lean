import Proofs.Poly1305.X86Emit
import Proofs.KzgComputeKzgProof.X86Code
import Proofs.KzgRootsOfUnity.Qualified.X86CallArgs

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.ComputeKzgProof.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_pc frame_effect)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (nearCall)

theorem input_pointer_effect (r : GPR) (base : Val) (delta : Int) (site : Nat) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site) (live : s.ms = none) :
    step (inputPointer r delta site) s =
      {s with
    regs := s.regs.set r (inputAddress base delta), rip := s.rip + 7#64} := by
  unfold inputPointer
  rw [step_lea _ _ _ live rfl]
  have value : (BitVec.ofNat 64 site + 7#64) + BitVec.ofInt 64 (delta - site - 7) =
      BitVec.ofInt 64 delta := by
    rw [← BitVec.ofInt_natCast]
    change (BitVec.ofInt 64 (site : Int) + BitVec.ofInt 64 7) + _ = _
    rw [← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 1
    omega
  simp [Ea.addr, Ea.offset, Value.writeView_q, pc, BitVec.add_assoc]
  rw [← BitVec.add_assoc (BitVec.ofNat 64 site), value]
  rfl


set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
def parseReady (base : Val) (s : Cpu) : Cpu :=
  {s with
    regs := (((s.regs.set .r13 (s.regs.get .r13 + 8#64)).set .rdx (s.regs.get .r13 + 8#64)).set .rdi (s.regs.get .rbp)).set
      .rsi (inputAddress base x86CountDelta)
    flags := Flags.add .q (s.regs.get .r13) 8 s.flags
    rip := s.rip + 17#64}

theorem prepare_parse_effect (base : Val) (s : Cpu) (pc : s.rip = base + 59#64) (live : s.ms = none) :
    execute prepareParse s = parseReady base s := by
  simp only [prepareParse,execute,List.foldl_cons,List.foldl_nil]
  rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live rfl,move_effect _ .rdx .r13 (by exact live),
      move_effect _ .rdi .rbp (by exact live),input_pointer_effect .rsi base _ _ _ (by simp only [Cpu.setRip,pc, BitVec.add_assoc]; rfl) (by exact live)]
  simp [parseReady,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.readOperand,Poly1305.addWord,Value.writeView_q,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.ComputeKzgProof.X86_64
