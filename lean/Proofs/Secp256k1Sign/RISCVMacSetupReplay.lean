import Proofs.Secp256k1Sign.RISCVMacSetup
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

theorem setup_mac_public (kind : HeaderKind) {s t : CPU} (pc : s.pc = t.pc)
    (sp : s.reg 2 = t.reg 2) : observations (setupMac kind) s = observations (setupMac kind) t := by
  change s.regs[2] = t.regs[2] at sp
  cases kind <;> simp [setupMac,observations,scalar,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.write,CPU.reg,CPU.put,pc,sp]

structure MacWrites (s : CPU) : Prop where
  sep : Access.permitted s.mem (.write (s.reg 2 + 120#64) .byte) = true
  len : Access.permitted s.mem (.write (s.reg 2 + 80#64) .double) = true
  cap : Access.permitted s.mem (.write (s.reg 2 + 192#64) .double) = true

theorem setup_mac_grants (kind : HeaderKind) {s : CPU} (w : MacWrites s) :
    DataGrants (setupMac kind) s := by
  obtain ⟨a,b,c⟩ := w
  simp [CPU.reg,Access.permitted] at a b c
  cases kind <;> simp (config := {decide := true}) [setupMac,DataGrants,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.write,CPU.reg,CPU.put,
    Access.permitted,Crypto.RISCV64.Width.store,Crypto.ARM64.Imported.canWrite_write64,
    Crypto.ARM64.Imported.canWrite_write8,BitVec.add_assoc,a,b,c]

theorem setup_mac_replay (j : MacIndex) {base s}
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset j))
    (code : Loaded (program base) s.mem) (exec : CodeGrants SignImage.RISCV64.instructions base s)
    (w : MacWrites s) :
    Replay (program base) s (observations (setupMac (macKind j)) s)
      (runOps (setupMac (macKind j)) s) := by
  obtain ⟨bytes,listed,_⟩ := setup_mac_bytes j
  exact fragment_replay (block_checked base listed bytes) pc code exec (setup_mac_grants _ w)

end Crypto.Secp256k1.Sign.RISCV64
