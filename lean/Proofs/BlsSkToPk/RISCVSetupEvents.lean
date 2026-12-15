import Proofs.BlsSkToPk.RISCVStaging
import Proofs.BlsSkToPk.RISCVCopyReplay
import Proofs.BlsG1Mul.RISCVStandardCopyTrace

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations DataGrants)
open Crypto.BlsG1Mul.Standard.RISCV64 (roundCopy copyPrefix copy_public)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem block_public (xy : Bool) {s t : CPU} (pc : s.pc = t.pc)
    (dst : s.reg 30#5 = t.reg 30#5) (src : s.reg 29#5 = t.reg 29#5)
    (countS : s.reg 7#5 = BitVec.ofNat 64 (limbs xy)) (countT : t.reg 7#5 = BitVec.ofNat 64 (limbs xy))
    (n : Nat) (bound : n ≤ limbs xy) : blockTrace s n = blockTrace t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ps := copy_prefix_registers xy s countS n (by omega)
    have pt := copy_prefix_registers xy t countT n (by omega)
    have samepc : (copyPrefix s n).pc = (copyPrefix t n).pc := by rw [ps.pc, pt.pc, pc]
    have samedst := ps.dest.trans (congrArg (fun p => p + BitVec.ofNat 64 (8 * n)) dst |>.trans pt.dest.symm)
    have samesrc := ps.source.trans (congrArg (fun p => p + BitVec.ofNat 64 (8 * n)) src |>.trans pt.source.symm)
    change blockTrace s n ++ observations roundCopy (copyPrefix s n) =
      blockTrace t n ++ observations roundCopy (copyPrefix t n)
    rw [ih (by omega), copy_public samepc samedst samesrc]

theorem generatorSetup_events (s : CPU) :
    DataGrants generatorSetup s ∧ observations generatorSetup s = [[.fetch s.pc 4],[.fetch (s.pc+4#64) 4],[.fetch (s.pc+8#64) 2],[.fetch (s.pc+10#64) 4],[.fetch (s.pc+14#64) 2]] := by
  rw [generator_setup_bytes]
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,trivial⟩,by
    simp (config := {decide := true}) [observations,Op.accesses,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]⟩

theorem oneSetup_events (s : CPU) :
    DataGrants oneSetup s ∧ observations oneSetup s = [[.fetch s.pc 4],[.fetch (s.pc+4#64) 4],[.fetch (s.pc+8#64) 4],[.fetch (s.pc+12#64) 4],[.fetch (s.pc+16#64) 2]] := by
  rw [one_setup_bytes]
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,trivial⟩,by
    simp (config := {decide := true}) [observations,Op.accesses,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]⟩

theorem mulArgs_events (s : CPU) :
    DataGrants mulArgs s ∧ observations mulArgs s = [[.fetch s.pc 2],[.fetch (s.pc+2#64) 2],[.fetch (s.pc+4#64) 2]] := by
  rw [mulArgs_bytes]
  exact ⟨⟨rfl,rfl,rfl,trivial⟩,by
    simp (config := {decide := true}) [observations,Op.accesses,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]⟩

theorem compressArgs_events (s : CPU) :
    DataGrants compressArgs s ∧ observations compressArgs s = [[.fetch s.pc 2],[.fetch (s.pc+2#64) 2]] := by
  rw [compressArgs_bytes]
  exact ⟨⟨rfl,rfl,trivial⟩,by
    simp (config := {decide := true}) [observations,Op.accesses,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]⟩

theorem success_events (s : CPU) :
    DataGrants success s ∧ observations success s = [[.fetch s.pc 2]] := by
  rw [success_bytes]
  exact ⟨⟨rfl,trivial⟩,by
    simp (config := {decide := true}) [observations,Op.accesses,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]⟩

end Crypto.BlsSkToPk.RISCV64
