import Proofs.Secp256k1Sign.RISCVStage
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

def StoreAccess (s : CPU) (off : Addr) :=
  ∀ i : Fin 4, (Access.write (s.reg 2 + off + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true

theorem store_grants {s : CPU} (off : Addr) (width last : Nat) (h : StoreAccess s off) :
    DataGrants (storeWords off width last) s := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  simp [CPU.reg,BitVec.add_assoc,Access.permitted] at a b c d
  simp (config := {decide := true}) [storeWords,DataGrants,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.write,CPU.reg,
    Access.permitted,Crypto.RISCV64.Width.store,Crypto.ARM64.Imported.canWrite_write64,BitVec.add_assoc,a,b,c,d]

attribute [local irreducible] runOps observations

theorem stage_replay {s : CPU} {base : Addr} (pc : s.pc = base + 0x63a#64)
    (code : Loaded (program base) s.mem) (exec : CodeGrants SignImage.RISCV64.instructions base s)
    (v : ∀ i < 32, (Access.read (Source.nonce.address s + BitVec.ofNat 64 i) .byte).permitted s.mem = true)
    (pool : ∀ i : Fin 4, (Access.read (s.reg 25 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true)
    (table : wordsAt s (s.reg 25) = orderWords) (w : StoreAccess s 488) :
    Replay (program base) s (observations stageCode s) (runOps stageCode s) := by
  have front := draw_replay pc code exec v pool
  have h := draw_effect s table
  have checked := block_checked base (off := 0x7d6) (by decide +kernel) store_bytes.2.2.1
  have q : (runOps drawCode s).pc = base + 0x7d6#64 := by rw [h.pc,pc,BitVec.add_assoc];rfl
  have data : StoreAccess (runOps drawCode s) 488 := by
    unfold StoreAccess
    rw [h.stack,h.memory]
    exact w
  rw [stageCode,observations_append,run_append]
  exact front.append (fragment_replay checked q (front.keeps_code code) (front.keeps_exec (r := ()) exec)
    (store_grants _ _ _ data))

theorem stage_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (base : s.reg 25 = t.reg 25) (ns : wordsAt s (s.reg 25) = orderWords)
    (nt : wordsAt t (t.reg 25) = orderWords) :
    observations stageCode s = observations stageCode t := by
  have u := draw_effect s ns
  have z := draw_effect t nt
  have paired := draw_public pc sp base
  rw [nonce_input_bytes] at paired
  change observations drawCode s = observations drawCode t at paired
  rw [stageCode,observations_append,observations_append,paired]
  exact congrArg (observations drawCode t ++ ·) (store_public 488 2 4 (s := runOps drawCode s)
    (t := runOps drawCode t) (by rw [u.pc,z.pc,pc]) (by rw [u.stack,z.stack,sp]))

end Crypto.Secp256k1.Sign.RISCV64
