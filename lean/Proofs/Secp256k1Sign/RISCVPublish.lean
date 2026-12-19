import Proofs.Secp256k1Sign.RISCVStartUp
import Proofs.Secp256k1Sign.RISCVReturn
import Proofs.Secp256k1Sign.OutputArea

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runOps observations advance loop reference
open Crypto.RISCV64 (Access)

structure PublishAccess (base : BitVec 64) (s : CPU) : Prop where
  area : OutputArea (s.reg 2) (s.reg 19) 992
  pool : Clear (s.reg 25) (s.reg 19)
  literal : readLimbs s.mem (base + 0x25f8#64) = halfOrder
  half : Clear (base + 0x25f8#64) (s.reg 19)
  away : ClearRange (s.reg 2) 992 (base + 0x25f8#64) 32
  read : Readable s.mem (base + 0x25f8#64)
  write : ∀ i : Fin 64, s.mem.canWrite ((s.reg 19) + BitVec.ofNat 64 i.val) 1 = true

variable {base d e z} {s t : CPU}

theorem PublishAccess.half_access (p : PublishAccess base s) (h : LoopResult base s t d e z) :
    Readable t.mem (base + 0x25f8#64) := by
  intro j
  have old := p.read j
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes] at old ⊢
  have same : t.mem.canRead (base + 0x25f8#64 + BitVec.ofNat 64 (8*j.val)) 8 =
      s.mem.canRead (base + 0x25f8#64 + BitVec.ofNat 64 (8*j.val)) 8 := by
    apply Crypto.ARM64.Imported.canRead_cells_eq
    intro k hk
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h.stable.range p.away _ (by omega)
  rw [same]
  exact old

theorem PublishAccess.exit_grants (p : PublishAccess base s) (h : LoopResult base s t d e z) :
    ExitAccess t := by
  have c := h.active.context.scalar
  refine ⟨c.read_slot 128 (by decide) (by decide),c.read_slot 160 (by decide) (by decide),
    c.read_pool,?_,?_,?_⟩
  · rw [h.pc,BitVec.add_assoc]; exact p.half_access h
  · intro j
    have w := c.point.mul.window
    have access := w.input _ ((w.toSpace.slot 128 32 (by decide)).2 _
      (Crypto.ARM64.Imported.caller_region_contains_offset _ (w.toSpace.slot 128 32 (by decide)).1 j.val j.isLt))
    change t.mem.canRead (t.reg 2 + 128#64 + BitVec.ofNat 64 j.val) 1 = true at access
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using access
  · intro j
    rw [h.held.output]
    have access := p.write j
    rw [← p.area.write h.stable j.val 1 (by omega)] at access
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using access

theorem PublishAccess.exit (p : PublishAccess base s) (h : LoopResult base s t d e z) :
    AtExit z t ∧ ExitAccess t := by
  have c := h.active.context.scalar
  refine ⟨⟨h.slots.bounded,h.winner,h.slots.x,h.slots.s,?_,c.order_words,?_,?_,?_,?_⟩,p.exit_grants h⟩
  · unfold Separate
    rw [h.held.stack,h.held.output]; exact p.area.apart 128 (by decide)
  · rw [h.pc,BitVec.add_assoc]
    exact (h.stable.first p.away (Nat.le_refl 32)).trans p.literal
  · rw [slot,h.held.stack,h.held.output]; exact p.area.apart 160 (by decide)
  · rw [h.held.pool,h.held.output]; exact p.pool
  · rw [h.pc,BitVec.add_assoc,h.held.output]; exact p.half

end Crypto.Secp256k1.Sign.RISCV64
