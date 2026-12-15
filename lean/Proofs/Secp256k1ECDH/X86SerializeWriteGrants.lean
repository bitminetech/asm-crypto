import Proofs.Secp256k1ECDH.X86SerializeGrants

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataPermitted writeWord move move_effect)

set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

private theorem one_store {a : Authority} (s : Cpu) (off : Nat)
    (grant : DataPermitted a (writeWord (s.regs.get .rbp + BitVec.ofNat 64 off))) :
    DataGrants a [⟨.mov .q (.mem (fromReg .rbp (BitVec.ofNat 64 off))) (.reg .rax), 4⟩] s := by
  refine ⟨⟨[writeWord (s.regs.get .rbp + BitVec.ofNat 64 off)], ?_, ?_⟩, trivial⟩
  · simp [observes, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, writeWord]
  · intro acc member
    have same : acc = writeWord (s.regs.get .rbp + BitVec.ofNat 64 off) := List.mem_singleton.mp member
    subst acc
    exact grant

theorem coordinate_word_grants {a : Authority} (s : Cpu) (r : GPR) (off : Nat) (live : s.ms = none)
    (grant : DataPermitted a (writeWord (s.regs.get .rbp + BitVec.ofNat 64 off))) :
    DataGrants a (coordinateWord r off) s := by
  let mid : Cpu := {s with regs := s.regs.set .rax (Value.bswap .q (s.regs.get r)), rip := s.rip + 6#64}
  have prefixEffect : execute [move .rax r, ⟨.bswap .q .rax, 3⟩] s = mid := by
    simp only [execute, List.foldl_cons, List.foldl_nil, move_effect _ _ _ live]
    have h : ({s with regs := s.regs.set .rax (s.regs.get r), rip := s.rip + 3#64} : Cpu).ms = none := live
    rw [swap_quad_effect _ _ _ h]
    simp [mid, Regs.get_set_same, Regs.set_set_same, BitVec.add_assoc]
  change DataGrants a ([move .rax r, ⟨.bswap .q .rax, 3⟩] ++
    [⟨.mov .q (.mem (fromReg .rbp (BitVec.ofNat 64 off))) (.reg .rax), 4⟩]) s
  rw [data_grants_append, prefixEffect]
  refine ⟨?_, one_store _ _ (by simpa [mid, Regs.get_set_ne] using grant)⟩
  exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩

end Crypto.Secp256k1.ECDH.X86_64
