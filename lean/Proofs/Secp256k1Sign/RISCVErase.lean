import Proofs.Secp256k1Sign.RISCVSeedBlock
import Proofs.Secp256k1Sign.RISCVLoop

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations DataGrants)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.RISCV64.Linked (Replay)

set_option maxRecDepth 28000
set_option maxHeartbeats 5000000

structure Erased (s t : CPU) : Prop where
  memory : t.mem = writeWords s.mem (s.reg 2 + 128#64) (fun _ => 0) 8
  pc : t.pc = s.pc + 16#64
  saved : ∀ r, t.reg r = s.reg r

theorem erase_effect (s : CPU) : Erased s (runOps eraseSlots s) := by
  constructor <;> simp (config := {decide := true}) [eraseSlots,writeWords,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc,CPU.write,Crypto.RISCV64.Width.store]

theorem erase_public {s t : CPU} (pc : s.pc = t.pc)
    (sp : s.reg 2 = t.reg 2) : observations eraseSlots s = observations eraseSlots t := by
  change s.regs[2] = t.regs[2] at sp
  simp [eraseSlots,observations,scalar,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.write,CPU.reg,pc,sp]


theorem erase_grants {s : CPU} (h : StoreAccess s 128) (g : StoreAccess s 160) :
    DataGrants eraseSlots s := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  have e := g 0
  have f := g 1
  have l := g 2
  have k := g 3
  simp [CPU.reg,BitVec.add_assoc,Access.permitted] at a b c d e f l k
  simp (config := {decide := true}) [eraseSlots,DataGrants,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.write,CPU.reg,
    Access.permitted,Crypto.RISCV64.Width.store,Crypto.ARM64.Imported.canWrite_write64,BitVec.add_assoc,a,b,c,d,e,f,l,k]


variable {base s t d e}

theorem Active.erase (h : Active base s d e) (pc : s.pc = base + 0x602#64) :
    Replay (program base) s (observations eraseSlots s) (runOps eraseSlots s) := by
  have c := h.context.scalar
  have frame : (Sign.RISCV64.frame s).base.toNat % 8 = 0 := by
    unfold Sign.RISCV64.frame
    rw [← Space.stack_zero]
    exact c.data.shape.space.aligned_stack 0 1120 (by decide) (by decide)
  exact erase_block_replay pc ⟨c.point.code,c.point.exec,frame,h.context.table⟩
    (erase_grants (c.write_slot 128 (by decide) (by decide)) (c.write_slot 160 (by decide) (by decide)))

theorem Erased.update (h : Erased s t) (space : Space (s.reg 2) 992) :
    BufferUpdate s.mem t.mem (s.reg 2) 992 128 64 := by
  apply BufferUpdate.child space (by decide) (link := 0) (bytes := 0) (by decide)
  intro p _ away _
  rw [h.memory]
  exact writeWords_outside _ _ _ _ _
    (Crypto.ARM64.Imported.caller_outside_delta _ (space.slot 128 64 (by decide)).1 p away)

end Crypto.Secp256k1.Sign.RISCV64
