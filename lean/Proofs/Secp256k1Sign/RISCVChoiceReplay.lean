import Proofs.Secp256k1Sign.RISCVExitAccess
import Proofs.Secp256k1Sign.RISCVChoice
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

def packAndSelect := packCode ++ selectCode

theorem pack_grants {s : CPU} (read : Readable s.mem (s.reg 2 + 808#64))
    (write : StoreAccess s 744) : DataGrants packCode s := by
  have f := fetch_effect s 808 4
  rw [packCode,dataGrants_append]
  refine ⟨fetch_wide _ read,store_grants _ _ _ ?_⟩
  unfold StoreAccess
  rw [f.stack,f.memory]
  exact write

theorem selection_grants (s : CPU) : DataGrants selectCode s :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem choice_replay {base s old nonce rr} (h : SelectionInput s old nonce rr)
    (pc : s.pc = base + 0x91a#64)
    (code : Loaded (program base) s.mem) (exec : CodeGrants SignImage.RISCV64.instructions base s)
    (read : Readable s.mem (s.reg 2 + 808#64)) (write : StoreAccess s 744) :
    Replay (program base) s (observations packAndSelect s) (runOps packAndSelect s) := by
  have p := pack_effect s
  have ok := block_checked base (off := 0x91a) (by decide +kernel) store_bytes.2.2.2.2
  have front := fragment_replay ok pc code exec (pack_grants read write)
  have next : (runOps packCode s).pc = base + 0x93a#64 := by rw [p.pc,pc,BitVec.add_assoc];rfl
  have checked := block_checked base (off := 0x93a) (by decide +kernel) pick_bytes.2
  rw [packAndSelect,observations_append,run_append]
  exact front.append (fragment_replay checked next (front.keeps_code code) (front.keeps_exec (r := ()) exec)
    (selection_grants _))

theorem choice_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations packAndSelect s = observations packAndSelect t := by
  have p := pack_effect s
  have q := pack_effect t
  have hk := (pick_public (s := runOps packCode s) (t := runOps packCode t)
    (by rw [p.pc,q.pc,pc])).2
  rw [packAndSelect,observations_append _ _ s,observations_append _ _ t]
  change _ ++ observations (qualify false ++ pick) _ = _ ++ observations (qualify false ++ pick) _
  rw [hk]
  apply congrArg (· ++ _)
  have f := fetch_effect s 808 4
  have g := fetch_effect t 808 4
  have pair := fetch_public 808 4 pc sp
  have store := store_public 744 4 4 (s := runOps (fetchWords 808 4) s) (t := runOps (fetchWords 808 4) t)
    (by rw [f.pc,g.pc,pc]) (by rw [f.stack,g.stack,sp])
  rw [packCode,observations_append _ _ s,observations_append _ _ t,pair,store]

end Crypto.Secp256k1.Sign.RISCV64
