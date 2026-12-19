import Proofs.P256Sign.ARMPowerEffect
import Proofs.P256Sign.ARMPointValues
import Proofs.P256Sign.ARMLeafPath
import Proofs.P256Sign.PowerData

namespace Crypto.P256.Sign.ARM64
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000

structure PowerAccess (os : SignImage.ARM64.System) (base sp pool : BitVec 64) (s : State) : Prop where
  affine : Affine.Context (base + destination os .affine) sp s
  data : PowerData s.mem sp pool (base + 0x1b70#64) 928
  table : Readable s.mem (orderRecord pool)
  exponent : Readable s.mem ⟨(base + 0x1b70#64),32⟩
  aligned : base.toNat % 4 = 0

variable {os base sp pool s v}

theorem PowerAccess.ready (h : PowerAccess os base sp pool s)
    (pos : AtScalar os base sp pool 6 s)
    (state : ScalarState s.mem sp 6 v) :
    PointAffine.ARM64.PowerReady (base + destination os .affine) s := by
  have w := h.affine.window
  have space := w.toSpace
  have low := space.lower
  have c := h.affine
  have ie : Crypto.Secp256k1.ModPow.ARM64.leftInput s = slotAt sp 872 32 := by rw [Crypto.Secp256k1.ModPow.ARM64.leftInput,pos.lhs]; rfl
  have oe : Crypto.Secp256k1.ModPow.ARM64.destination s = slotAt sp 904 32 := by rw [Crypto.Secp256k1.ModPow.ARM64.destination,pos.output]; rfl
  have pe : Crypto.Secp256k1.ModPow.ARM64.publicInput s = (⟨(base + 0x1b70#64),32⟩ : Region) := by rw [Crypto.Secp256k1.ModPow.ARM64.publicInput,pos.rhs]; rfl
  have ce : Crypto.Secp256k1.ModPow.ARM64.constants s = orderRecord pool := by rw [Crypto.Secp256k1.ModPow.ARM64.constants,pos.modulus]; rfl
  have se : Crypto.Secp256k1.ModPow.ARM64.stack s = substack sp 0 192 := by rw [Crypto.Secp256k1.ModPow.ARM64.stack,pos.stack,Space.stack_zero]
  have ip := (w.permit (space.slot 872 32 (by decide))).1
  have op := (w.permit (space.slot 904 32 (by decide))).2
  have fp := w.permit (space.stack 0 192 (by decide))
  have fi := (space.stack 0 192 (by decide)).2
  have oi := (space.slot 904 32 (by decide)).2
  have left := ScalarState.left (j := 6) state
  have mod := h.data.literal.modulus
  have inv := h.data.literal.inverse
  have first := h.data.one
  have pc : s.pc = PointAffine.ARM64.powerBase (base + destination os .affine) := by
    rw [pos.pc,PointAffine.ARM64.powerBase,BitVec.add_assoc]
    rfl
  have align := h.aligned
  exact {
    pc := pc
    alive := pos.live
    code := c.loaded (.leaf .exponentiate)
    child := c.loaded (.leaf .multiply)
    validCode := c.powerCodeValid
    validChild := c.multiplyCodeValid
    stackSize := by rw [pos.stack]; omega
    stackAlignment := by rw [pos.stack]; exact space.aligned
    returnAlignment := by rw [pos.link]; change (base + BitVec.ofNat 64 (scalarPC 7)).toNat % 4 = 0; have al : (BitVec.ofNat 64 (scalarPC 7)).toNat % 4 = 0 := (by decide); bv_omega
    baseAlignment := by rw [ie]; exact space.slot_align _ _ (by decide)
    exponentAlignment := by rw [pe]; exact h.data.aligned
    tableAlignment := by rw [ce]; exact h.data.shape.aligned
    outputAlignment := by rw [oe]; exact space.slot_align _ _ (by decide)
    baseValid := by rw [ie]; exact ip.valid
    exponentValid := by rw [pe]; exact h.data.valid
    tableValid := by rw [ce]; exact h.data.shape.valid
    outputValid := by rw [oe]; exact op.valid
    stackBase := by rw [se,ie]; exact space.stack_slot _ _ _ _ (by decide) (by decide)
    stackExponent := by rw [se,pe]; exact fi.away h.data.away
    stackTable := by rw [se,ce]; exact fi.away h.data.shape.away
    stackOutput := by rw [se,oe]; exact space.stack_slot _ _ _ _ (by decide) (by decide)
    stackCode := by rw [se]; exact fi.away c.clearPowerCode
    stackChild := by rw [se]; exact fi.away c.clearMultiplyCode
    outputBase := by rw [oe,ie]; exact space.slots _ _ _ _ (by decide) (by decide) (by decide)
    outputExponent := by rw [oe,pe]; exact oi.away h.data.away
    outputTable := by rw [oe,ce]; exact oi.away h.data.shape.away
    outputCode := by rw [oe]; exact oi.away c.clearPowerCode
    outputChild := by rw [oe]; exact oi.away c.clearMultiplyCode
    stackRead := by rw [se]; exact fp.1.read
    stackWrite := by rw [se]; exact fp.2.write
    baseRead := by rw [ie]; exact ip.read
    expRead := by rw [pe]; exact h.exponent.read
    tableRead := by rw [ce]; exact h.table.read
    outputWrite := by rw [oe]; exact op.write
    modulo := by simp only [Crypto.Secp256k1.ModPow.ARM64.modulusValue,Crypto.Secp256k1.ModPow.ARM64.inverseWord,pos.modulus,mod,inv]; exact order_modulus
    baseReduced := by simp only [Crypto.Secp256k1.ModPow.ARM64.originalBase,Crypto.Secp256k1.ModPow.ARM64.baseInput,Crypto.Secp256k1.ModPow.ARM64.modulusValue,pos.lhs,pos.modulus,mod]; exact left
    tableOne := by simp only [Crypto.Secp256k1.ModPow.ARM64.modulusValue,pos.modulus,mod]; exact first }

end Crypto.P256.Sign.ARM64
