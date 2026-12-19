import Proofs.Secp256k1Sign.RISCVExitAccess
import Proofs.Secp256k1Sign.RISCVDigest
import Proofs.Secp256k1Sign.RISCVPointArgs

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations_append DataGrants dataGrants_append observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.Poly1305.RISCV64 (CodeGrants)
open AES128GHASH.RV64 (LoadRegs load_be_grants)

set_option maxRecDepth 26000
set_option maxHeartbeats 2500000

open Crypto.Secp256k1.PublicKey (orderWords)

attribute [local irreducible] runOps observations

theorem digest_public {s t : CPU} (pc : s.pc = t.pc) (ptr : s.reg 18 = t.reg 18)
    (base : s.reg 25 = t.reg 25) :
    observations digestCode s = observations digestCode t := by
  have left := read_input .hash s
  have right := read_input .hash t
  have input := input_public .hash pc ptr
  have red := reduction_public (s := runOps (loadInput .hash) s) (t := runOps (loadInput .hash) t)
    (by rw [left.pc,right.pc,pc])
    (by rw [left.saved 25 (by decide) (by decide) (by decide) (by decide) (by decide),
      right.saved 25 (by decide) (by decide) (by decide) (by decide) (by decide),base])
  rw [digestCode,observations_append _ _ s,observations_append _ _ t,input,red]

theorem digest_replay {base s} (pc : s.pc = base + 468#64)
    (code : Loaded (program base) s.mem) (exec : CodeGrants SignImage.RISCV64.instructions base s)
    (read : ∀ i < 32, (Access.read (Source.hash.address s + BitVec.ofNat 64 i) .byte).permitted s.mem = true)
    (pool : Readable s.mem (s.reg 25)) :
    Replay (program base) s (observations digestCode s) (runOps digestCode s) := by
  have ok := block_checked base (off := 468) (by decide +kernel) digest_bytes
  apply fragment_replay ok pc code exec
  rw [digestCode,dataGrants_append]
  refine ⟨source_grants _ _ read,reduction_grants ?_⟩
  have f := read_input .hash s
  rw [f.memory,f.saved 25 (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact pool

theorem private_store_replay {base s} (pc : s.pc = base + 460#64)
    (code : Loaded (program base) s.mem) (exec : CodeGrants SignImage.RISCV64.instructions base s)
    (write : StoreAccess s 424) :
    Replay (program base) s (observations (storeWords 424 2 2) s) (runOps (storeWords 424 2 2) s) :=
  fragment_replay (block_checked base (off := 460) (by decide +kernel) store_bytes.1)
    pc code exec (store_grants 424 2 2 write)

end Crypto.Secp256k1.Sign.RISCV64
