import Proofs.P256Sign.RISCVPowerEffect
import Proofs.P256Sign.RISCVPointValues
import Proofs.P256Sign.RISCVLeafPath
import Proofs.P256Sign.PowerData

namespace Crypto.P256.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000

structure PowerAccess (base sp pool : BitVec 64) (s : CPU) : Prop where
  affine : Affine.Context (base + destination .affine) sp s
  data : PowerData s.mem sp pool (base + 0x2768#64) 992
  table : Readable s.mem (orderRecord pool)
  exponent : Readable s.mem ⟨(base + 0x2768#64),32⟩
  aligned : base.toNat % 2 = 0

variable {base sp pool s v}

theorem PowerAccess.ready (h : PowerAccess base sp pool s)
    (pos : AtScalar base sp pool 6 s)
    (state : ScalarState s.mem sp 6 v) :
    PointAffine.RISCV64.PowerReady (base + destination .affine) s := by
  have w := h.affine.window
  have space := w.toSpace
  have low := space.lower
  have c := h.affine
  have ie : Crypto.Secp256k1.ModPow.RISCV64.input s = slotAt sp 872 32 := by rw [Crypto.Secp256k1.ModPow.RISCV64.input,pos.lhs]; rfl
  have oe : Crypto.Secp256k1.ModPow.RISCV64.destination s = slotAt sp 904 32 := by rw [Crypto.Secp256k1.ModPow.RISCV64.destination,pos.output]; rfl
  have pe : Crypto.Secp256k1.ModPow.RISCV64.exponentInput s = (⟨(base + 0x2768#64),32⟩ : Region) := by rw [Crypto.Secp256k1.ModPow.RISCV64.exponentInput,pos.rhs]; rfl
  have ce : Crypto.Secp256k1.ModPow.RISCV64.configuration s = orderRecord pool := by rw [Crypto.Secp256k1.ModPow.RISCV64.configuration,pos.modulus]; rfl
  have se : Crypto.Secp256k1.ModPow.RISCV64.stack s = substack sp 0 240 := by rw [Crypto.Secp256k1.ModPow.RISCV64.stack,pos.stack,Space.stack_zero]
  have ip := (w.permit (space.slot 872 32 (by decide))).1
  have op := (w.permit (space.slot 904 32 (by decide))).2
  have fp := w.permit (space.stack 0 240 (by decide))
  have fi := (space.stack 0 240 (by decide)).2
  have oi := (space.slot 904 32 (by decide)).2
  have left := ScalarState.left (j := 6) state
  have mod : (Crypto.P256.ModAdd.RISCV64.readLimbs s.mem pool).value = order := h.data.literal.modulus
  have inv := h.data.literal.inverse
  have first := h.data.one
  have pc : s.pc = PointAffine.RISCV64.powerBase (base + destination .affine) := by
    rw [pos.pc,PointAffine.RISCV64.powerBase,BitVec.add_assoc]
    rfl
  have align := h.aligned
  exact {
    pc := pc
    code := ⟨fun r => c.code.bytes (.leaf r), fun r => c.code.readOnly (.leaf r)⟩
    codeExtent := c.codeExtent
    codeAligned := c.codeAligned
    codeExecutable := c.codeExec
    stackAvailable := by rw [pos.stack]; omega
    stackAligned := by rw [pos.stack]; exact space.aligned
    returnAligned := by rw [pos.link]; have al : (BitVec.ofNat 64 (scalarPC ((6 : Fin 9).val + 1))).toNat % 2 = 0 := (by decide); bv_omega
    source := by rw [ie]; exact ⟨ip.valid,space.slot_align _ _ (by decide),ip.read⟩
    exponent := by rw [pe]; exact ⟨h.data.valid,h.data.aligned,h.exponent.read⟩
    table := by rw [ce]; exact ⟨h.data.shape.valid,h.data.shape.aligned,h.table.read⟩
    target := by rw [oe]; exact ⟨op.valid,space.slot_align _ _ (by decide),op.write⟩
    stackRead := by rw [se]; exact fp.1.read
    stackWrite := by rw [se]; exact fp.2.write
    targetInput := by rw [oe,ie]; exact space.slots _ _ _ _ (by decide) (by decide) (by decide)
    targetExp := by rw [oe,pe]; exact oi.away h.data.away
    targetConfig := by rw [oe,ce]; exact oi.away h.data.shape.away
    stackInput := by rw [se,ie]; exact space.stack_slot _ _ _ _ (by decide) (by decide)
    stackExponent := by rw [se,pe]; exact fi.away h.data.away
    stackConfig := by rw [se,ce]; exact fi.away h.data.shape.away
    stackTarget := by rw [se,oe]; exact space.stack_slot _ _ _ _ (by decide) (by decide)
    modulo := by
      simp only [Crypto.Secp256k1.ModPow.RISCV64.initialModulus,Crypto.Secp256k1.ModPow.RISCV64.initialInverse,Crypto.Secp256k1.ModPow.RISCV64.configuration,pos.modulus,mod,inv]
      exact order_modulus
    reduced := by
      simp only [Crypto.Secp256k1.ModPow.RISCV64.initialBase,Crypto.Secp256k1.ModPow.RISCV64.input,Crypto.Secp256k1.ModPow.RISCV64.initialModulus,Crypto.Secp256k1.ModPow.RISCV64.configuration,pos.modulus,pos.lhs,mod]
      exact left
    one := by
      simp only [Crypto.Secp256k1.ModPow.RISCV64.initialOne,Crypto.Secp256k1.ModPow.RISCV64.initialModulus,Crypto.Secp256k1.ModPow.RISCV64.configuration,pos.modulus,mod]
      exact first }

end Crypto.P256.Sign.RISCV64
