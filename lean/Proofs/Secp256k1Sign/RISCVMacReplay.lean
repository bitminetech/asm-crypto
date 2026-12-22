import Proofs.Secp256k1Sign.RISCVMacCopy
import Proofs.Secp256k1Sign.RISCVStageReplay
import Proofs.Secp256k1Sign.RISCVExitAccess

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

theorem save_tag_public (key : Bool) {s t : CPU} (pc : s.pc = t.pc)
    (sp : s.reg 2 = t.reg 2) : observations (saveTag key) s = observations (saveTag key) t := by
  change s.regs[2] = t.regs[2] at sp
  simp [saveTag,observations,scalar,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.write,CPU.reg,CPU.put,pc,sp]

theorem save_tag_grants (key : Bool) {s : CPU} (r : Readable s.mem (s.reg 2 + 392#64))
    (w : StoreAccess s (if key then 24#64 else 88#64)) : DataGrants (saveTag key) s := by
  have a := r 0
  have b := r 1
  have c := r 2
  have d := r 3
  have e := w 0
  have f := w 1
  have g := w 2
  have h := w 3
  simp [CPU.reg,BitVec.add_assoc,Access.permitted] at a b c d e f g h
  simp (config := {decide := true}) [saveTag,DataGrants,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.write,CPU.reg,CPU.put,
    Access.permitted,Crypto.RISCV64.Width.store,Crypto.ARM64.Imported.canWrite_write64,
    Crypto.ARM64.Imported.canRead_write64,BitVec.add_assoc,a,b,c,d,e,f,g,h]
  repeat' apply Crypto.ARM64.Imported.canRead_write64
  exact d.2

theorem save_tag_replay (j : MacIndex) {base s}
    (pc : s.pc = base + BitVec.ofNat 64 (returnOffset j))
    (code : Loaded (program base) s.mem) (exec : CodeGrants SignImage.RISCV64.instructions base s)
    (r : Readable s.mem (s.reg 2 + 392#64)) (w : StoreAccess s (if replacesKey j then 24#64 else 88#64)) :
    Replay (program base) s (observations (saveTag (replacesKey j)) s)
      (runOps (saveTag (replacesKey j)) s) := by
  obtain ⟨bytes,listed,_⟩ := save_tag_bytes j
  exact fragment_replay (block_checked base listed bytes) pc code exec (save_tag_grants _ r w)

end Crypto.Secp256k1.Sign.RISCV64
