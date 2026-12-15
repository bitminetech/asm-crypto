import Proofs.Secp256k1ECDH.X86SerializeWriteGrants

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted writeWord)

set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

theorem coordinate_output_grants {a : Authority} (s : Cpu) (off : Nat) (live : s.ms = none)
    (grant : ∀ i < 4, DataPermitted a (writeWord (s.regs.get .rbp + BitVec.ofNat 64 (off + 8 * i)))) :
    DataGrants a (coordinateOutput off) s := by
  let a1 := execute (coordinateWord .r11 off) s
  let a2 := execute (coordinateWord .r10 (off + 8)) a1
  let a3 := execute (coordinateWord .r9 (off + 16)) a2
  have e1 : a1 = {s with
      regs := s.regs.set .rax (Value.bswap .q (s.regs.get .r11))
      mem := s.mem.writeSize .q (s.regs.get .rbp + BitVec.ofNat 64 off) (Value.bswap .q (s.regs.get .r11))
      rip := s.rip + 10#64} := coordinate_word_effect _ _ _ live
  have e2 : a2 = {a1 with
      regs := a1.regs.set .rax (Value.bswap .q (a1.regs.get .r10))
      mem := a1.mem.writeSize .q (a1.regs.get .rbp + BitVec.ofNat 64 (off + 8)) (Value.bswap .q (a1.regs.get .r10))
      rip := a1.rip + 10#64} := coordinate_word_effect _ _ _ (by rw [e1]; exact live)
  have e3 : a3 = {a2 with
      regs := a2.regs.set .rax (Value.bswap .q (a2.regs.get .r9))
      mem := a2.mem.writeSize .q (a2.regs.get .rbp + BitVec.ofNat 64 (off + 16)) (Value.bswap .q (a2.regs.get .r9))
      rip := a2.rip + 10#64} := coordinate_word_effect _ _ _ (by rw [e2, e1]; exact live)
  unfold coordinateOutput
  simp only [data_grants_append, Crypto.Poly1305.X86_64.execute_append]
  change (((DataGrants a (coordinateWord .r11 off) s ∧
    DataGrants a (coordinateWord .r10 (off + 8)) a1) ∧
    DataGrants a (coordinateWord .r9 (off + 16)) a2) ∧
    DataGrants a (coordinateWord .r8 (off + 24)) a3)
  refine ⟨⟨⟨coordinate_word_grants _ _ _ live (by simpa using grant 0 (by decide)), ?_⟩, ?_⟩, ?_⟩
  · apply coordinate_word_grants _ _ _ (by rw [e1]; exact live)
    simpa [e1, Regs.get_set_ne] using grant 1 (by decide)
  · apply coordinate_word_grants _ _ _ (by rw [e2, e1]; exact live)
    simpa [e2, e1, Regs.get_set_ne] using grant 2 (by decide)
  · apply coordinate_word_grants _ _ _ (by rw [e3, e2, e1]; exact live)
    simpa [e3, e2, e1, Regs.get_set_ne] using grant 3 (by decide)

end Crypto.Secp256k1.ECDH.X86_64
