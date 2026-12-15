import Proofs.BlsAggregateKeys.RISCVMove
namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations execute)
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

theorem repeat_public (s t : CPU) (pc : s.pc = t.pc) (a : s.reg 12 = t.reg 12)
    (b : s.reg 13 = t.reg 13) :
    observations repeatWord s = observations repeatWord t ∧ (observations repeatWord s).length = 5 := by
  have src : s.regs[12] = t.regs[12] := a
  have dst : s.regs[13] = t.regs[13] := b
  simp (config := {decide := true}) [repeatWord,transfer,testLimit,execute,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,src,dst,pc]

theorem transfer_public (s t : CPU)
    (a : ∀ i ≤ 18, Copied s (copied s i) i) (b : ∀ i ≤ 18, Copied t (copied t i) i)
    (pc : s.pc = t.pc) (src : s.reg 12 = t.reg 12) (dst : s.reg 13 = t.reg 13)
    (n : Nat) (bound : n ≤ 18) :
    transferTrace s n = transferTrace t n ∧ (transferTrace s n).length = 5*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨eq,len⟩ := ih (by omega)
    have x := a n (by omega)
    have y := b n (by omega)
    obtain ⟨e,l⟩ := repeat_public (copied s n) (copied t n) (by rw [x.pc,y.pc,pc])
      (by rw [x.source,y.source,src]) (by rw [x.target,y.target,dst])
    rw [transferTrace,transferTrace,List.length_append,len,l,eq,e]
    exact ⟨rfl,by rw [Nat.mul_succ]⟩

end Crypto.BlsAggregateKeys.RISCV64
