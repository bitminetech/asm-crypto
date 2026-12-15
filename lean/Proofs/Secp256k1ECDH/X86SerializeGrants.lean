import Proofs.Secp256k1ECDH.X86EncodedOutput
import Proofs.Poly1305.X86AeadMacArgs

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted loadWord load_word_effect load_word_accesses readWord)

set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

private theorem one_load {a : Authority} (s : Cpu) (r : GPR) (off : Val)
    (grant : DataPermitted a (readWord (s.regs.get .rsp + off))) :
    DataGrants a [loadWord r .rsp off 8] s := by
  refine ⟨⟨[readWord (s.regs.get .rsp + off)], ?_, ?_⟩, trivial⟩
  · rw [ordinary_access _ _ rfl, load_word_accesses]
  · intro acc member
    have same : acc = readWord (s.regs.get .rsp + off) := List.mem_singleton.mp member
    subst acc
    exact grant

/-- The coordinate load needs only the four declared stack-word read grants. -/
theorem coordinate_source_grants {a : Authority} (s : Cpu) (off : Nat) (live : s.ms = none)
    (grant : ∀ i < 4, DataPermitted a (readWord (s.regs.get .rsp + BitVec.ofNat 64 (off + 8 * i)))) :
    DataGrants a (coordinateSource off) s := by
  let a1 := {s with regs := s.regs.set .r8 (s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 off)), rip := s.rip + 8#64}
  let a2 := {a1 with regs := a1.regs.set .r9 (a1.mem.readSize .q (a1.regs.get .rsp + BitVec.ofNat 64 (off + 8))), rip := a1.rip + 8#64}
  let a3 := {a2 with regs := a2.regs.set .r10 (a2.mem.readSize .q (a2.regs.get .rsp + BitVec.ofNat 64 (off + 16))), rip := a2.rip + 8#64}
  change DataGrants a ([loadWord .r8 .rsp (BitVec.ofNat 64 off) 8] ++
    ([loadWord .r9 .rsp (BitVec.ofNat 64 (off + 8)) 8] ++
    ([loadWord .r10 .rsp (BitVec.ofNat 64 (off + 16)) 8] ++
    [loadWord .r11 .rsp (BitVec.ofNat 64 (off + 24)) 8]))) s
  rw [data_grants_append]
  refine ⟨one_load _ _ _ (by simpa using grant 0 (by decide)), ?_⟩
  change DataGrants a (_ ++ _) (step (loadWord .r8 .rsp (BitVec.ofNat 64 off) 8) s)
  rw [show step (loadWord .r8 .rsp (BitVec.ofNat 64 off) 8) s = a1 from load_word_effect _ _ _ _ _ live,
    data_grants_append]
  refine ⟨one_load _ _ _ (by simpa [a1, Regs.get_set_ne] using grant 1 (by decide)), ?_⟩
  change DataGrants a (_ ++ _) (step (loadWord .r9 .rsp (BitVec.ofNat 64 (off + 8)) 8) a1)
  rw [show step (loadWord .r9 .rsp (BitVec.ofNat 64 (off + 8)) 8) a1 = a2 from load_word_effect _ _ _ _ _ live,
    data_grants_append]
  refine ⟨one_load _ _ _ (by simpa [a2, a1, Regs.get_set_ne] using grant 2 (by decide)), ?_⟩
  change DataGrants a [_] (step (loadWord .r10 .rsp (BitVec.ofNat 64 (off + 16)) 8) a2)
  rw [show step (loadWord .r10 .rsp (BitVec.ofNat 64 (off + 16)) 8) a2 = a3 from load_word_effect _ _ _ _ _ live]
  exact one_load _ _ _ (by simpa [a3, a2, a1, Regs.get_set_ne] using grant 3 (by decide))

end Crypto.Secp256k1.ECDH.X86_64
