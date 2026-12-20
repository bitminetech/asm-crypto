import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRowSource
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerColumns

set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Reg Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li lift)
open Crypto.Keccak256 (byteLength)
open Crypto.AES128CTR.RISCV64 (decodeChunk)

open Crypto.HMACSHA256.RISCV64 (frameSlot_mem)

structure Preserves (s u : CPU) : Prop where
  cfg : u.reg 9 = s.reg 9
  blobs : u.reg 18 = s.reg 18
  keys : u.reg 19 = s.reg 19
  proofs : u.reg 20 = s.reg 20
  scratch : u.reg 21 = s.reg 21
  out : u.reg 22 = s.reg 22
  count : u.reg 23 = s.reg 23
  cg : u.reg 25 = s.reg 25
  pg : u.reg 26 = s.reg 26
  zs : u.reg 27 = s.reg 27
  ys : u.reg 8 = s.reg 8
  index : u.reg 24 = s.reg 24

theorem Preserves.trans {s u t : CPU} (one : Preserves s u) (two : Preserves u t) :
    Preserves s t :=
  ⟨two.cfg.trans one.cfg,
    two.blobs.trans one.blobs,
    two.keys.trans one.keys,
    two.proofs.trans one.proofs,
    two.scratch.trans one.scratch,
    two.out.trans one.out,
    two.count.trans one.count,
    two.cg.trans one.cg,
    two.pg.trans one.pg,
    two.zs.trans one.zs,
    two.ys.trans one.ys,
    two.index.trans one.index⟩

theorem Preserves.saved {s u : CPU}
    (h : ∀ slot ∈ Crypto.HMACSHA256.RISCV64.frameSlots, u.reg slot.register = s.reg slot.register) :
    Preserves s u :=
  ⟨h _ (frameSlot_mem 2),
    h _ (frameSlot_mem 3),
    h _ (frameSlot_mem 4),
    h _ (frameSlot_mem 5),
    h _ (frameSlot_mem 6),
    h _ (frameSlot_mem 7),
    h _ (frameSlot_mem 8),
    h _ (frameSlot_mem 10),
    h _ (frameSlot_mem 11),
    h _ (frameSlot_mem 12),
    h _ (frameSlot_mem 1),
    h _ (frameSlot_mem 9)⟩

theorem Preserves.fixed {s u : CPU}
    (h : ∀ i : Fin 13, u.reg (Crypto.Kzg.FrFromDigest.RISCV64.savedReg i) =
      s.reg (Crypto.Kzg.FrFromDigest.RISCV64.savedReg i)) :
    Preserves s u :=
  ⟨h 2,
    h 3,
    h 4,
    h 5,
    h 6,
    h 7,
    h 8,
    h 10,
    h 11,
    h 12,
    h 1,
    h 9⟩

theorem Preserves.next (check : Check) (base : BitVec 64) (s : CPU) :
    Preserves s (Reject.next check base s) := by
  cases check <;> constructor <;> rfl

#print axioms Preserves.trans
#print axioms Preserves.saved
#print axioms Preserves.fixed
#print axioms Preserves.next
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64
