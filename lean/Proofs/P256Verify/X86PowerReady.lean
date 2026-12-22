import Proofs.P256Sign.X86PowerEffect
import Proofs.P256Verify.X86StablePoint
import Proofs.P256Verify.X86LeafPath
import Proofs.P256Verify.PowerData

namespace Crypto.P256.Verify.X86_64
open Sign (order)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Authority)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000

structure PowerAccess (base sp pool : BitVec 64) (a : Authority) (s : Cpu) : Prop where
  affine : Affine.Context (base + destination .affine) sp a s
  data : PowerData (byteView s.mem) sp pool (base + 0x1af8#64) 920
  table : Crypto.Secp256k1.ModPow.X86_64.Readable (orderRecord pool) a
  exponent : Crypto.Secp256k1.ModPow.X86_64.Readable ⟨(base + 0x1af8#64),32⟩ a
  link : canonical (base + BitVec.ofNat 64 (scalarPC 2)) = true

variable {base sp pool a s v}

theorem PowerAccess.ready (h : PowerAccess base sp pool a s)
    (pos : AtScalar base sp pool 1 s)
    (state : ScalarState (byteView s.mem) sp 1 v) :
    PointAffine.X86_64.PowerReady (base + destination .affine) s a := by
  have w := h.affine.window
  have space := w.toSpace
  have low := space.lower
  have c := h.affine
  have ie : Crypto.Secp256k1.ModPow.X86_64.input s = slotAt sp 736 32 := by rw [Crypto.Secp256k1.ModPow.X86_64.input,pos.lhs]; rfl
  have oe : Crypto.Secp256k1.ModPow.X86_64.destination s = slotAt sp 640 32 := by rw [Crypto.Secp256k1.ModPow.X86_64.destination,pos.output]; rfl
  have pe : Crypto.Secp256k1.ModPow.X86_64.exponentInput s = (⟨(base + 0x1af8#64),32⟩ : Region) := by rw [Crypto.Secp256k1.ModPow.X86_64.exponentInput,pos.rhs]; rfl
  have ce : Crypto.Secp256k1.ModPow.X86_64.constants s = orderRecord pool := by rw [Crypto.Secp256k1.ModPow.X86_64.constants,pos.modulus]; rfl
  have se : Crypto.Secp256k1.ModPow.X86_64.stack s = substack sp 8 208 := by rw [Crypto.Secp256k1.ModPow.X86_64.stack,pos.stack]; rfl
  have ip := (w.permit (space.slot 736 32 (by decide))).1
  have op := (w.permit (space.slot 640 32 (by decide))).2
  have fp := w.permit (space.stack 8 208 (by decide))
  have fi := (space.stack 8 208 (by decide)).2
  have oi := (space.slot 640 32 (by decide)).2
  have left := ScalarState.left (j := 1) state
  have mod := h.data.literal.modulus
  have inv := h.data.literal.inverse
  have first := h.data.one
  have pc : s.rip = PointAffine.X86_64.powerBase (base + destination .affine) := by
    rw [pos.pc,PointAffine.X86_64.powerBase,BitVec.add_assoc]
    rfl
  have le : Crypto.Secp256k1.ModPow.X86_64.returnSlot s = substack sp 0 8 := by rw [Crypto.Secp256k1.ModPow.X86_64.returnSlot,pos.stack,Space.link_slot]
  have lp := (w.permit (space.stack 0 8 (by decide))).1
  have bound := space.child_stack 208 (by decide)
  exact {
    pc := pc
    live := pos.live
    code := c.code (.leaf .power)
    child := c.code (.leaf .multiply)
    codeValid := c.powerCodeValid
    childValid := c.multiplyCodeValid
    codeAccess := c.access (.leaf .power)
    childAccess := c.access (.leaf .multiply)
    available := by rw [pos.stack]; exact bound.1
    stackAlignment := by rw [pos.stack]; exact bound.2
    source := by rw [ie]; exact ⟨ip.valid,ip.grant⟩
    exponent := by rw [pe]; exact h.exponent
    config := by rw [ce]; exact h.table
    result := by rw [oe]; exact ⟨op.valid,op.grant⟩
    link := by rw [le]; exact ⟨lp.valid,lp.grant⟩
    frameRead := by rw [se]; exact fp.1.grant
    frameWrite := by rw [se]; exact fp.2.grant
    frameInput := by rw [se,ie]; exact space.stack_slot _ _ _ _ (by decide) (by decide)
    frameExponent := by rw [se,pe]; exact fi.away h.data.away
    frameTable := by rw [se,ce]; exact fi.away h.data.shape.away
    frameResult := by rw [se,oe]; exact space.stack_slot _ _ _ _ (by decide) (by decide)
    frameLink := by rw [se,le]; exact space.return_slot _ (by decide)
    resultInput := by rw [oe,ie]; exact space.slots _ _ _ _ (by decide) (by decide) (by decide)
    resultExp := by rw [oe,pe]; exact oi.away h.data.away
    resultTable := by rw [oe,ce]; exact oi.away h.data.shape.away
    resultLink := by rw [oe,le]; exact fun p hit => space.stack_slot 0 8 640 32 (by decide) (by decide) p ⟨hit.2,hit.1⟩
    returnCanonical := by simp only [Crypto.Secp256k1.ModPow.X86_64.returnSlot,pos.link]; exact h.link
    modulo := by
      simp only [Crypto.Secp256k1.ModPow.X86_64.initialModulus,Crypto.Secp256k1.ModPow.X86_64.initialInverse,Crypto.Secp256k1.ModPow.X86_64.constants,pos.modulus,Sign.X86_64.x86_limbs,byteView_read64,mod,inv]
      exact order_modulus
    reduced := by
      simp only [Crypto.Secp256k1.ModPow.X86_64.initialBase,Crypto.Secp256k1.ModPow.X86_64.input,Crypto.Secp256k1.ModPow.X86_64.initialModulus,Crypto.Secp256k1.ModPow.X86_64.constants,pos.modulus,pos.lhs,Sign.X86_64.x86_limbs,mod]
      exact left
    one := by
      simp only [Crypto.Secp256k1.ModPow.X86_64.initialOne,Crypto.Secp256k1.ModPow.X86_64.initialModulus,Crypto.Secp256k1.ModPow.X86_64.constants,pos.modulus,Sign.X86_64.x86_limbs,mod]
      exact first }

end Crypto.P256.Verify.X86_64
