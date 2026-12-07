import Proofs.Ed25519PublicKey.RISCV64ReboundEncoderResult

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset address_delta)
open Crypto.Ed25519.PublicKey (CallerGeometry stackAllocation outputRegion)

private theorem rootEncoderReturn_memory (s : CPU) :
    (encodeReturned s).mem = (encodeStored s).mem := by
  unfold encodeReturned encodeReturnCode
  exact caller_return_memory 96 _

private theorem rootEncoderSlot (sp : Addr) (i : Fin 13) (j : Fin 8) :
    sp - 112#64 + wordOffset i.val + BitVec.ofNat 64 j.val =
      sp - 1664#64 + BitVec.ofNat 64 (1552 + 8 * i.val + j.val) := by
  have base : sp - 112#64 = sp - 1664#64 + BitVec.ofNat 64 1552 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  unfold wordOffset
  rw [BitVec.ofNat_add, BitVec.ofNat_add, base]
  ac_rfl

private theorem rootEncoderSlotBounds (fr : Addr) (i : Fin 13) (j : Fin 8) :
    let p := fr + BitVec.ofNat 64 (1552 + 8 * i.val + j.val)
    336 ≤ (p - (fr + 1152#64 - 240#64)).toNat ∧ 104 ≤ (p - (fr + 1248#64)).toNat := by
  dsimp only
  have reduce : fr + 1152#64 - 240#64 = fr + 912#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [reduce]
  have hi := i.isLt
  have hj := j.isLt
  constructor
  · rw [show fr + BitVec.ofNat 64 (1552 + 8 * i.val + j.val) =
      fr + 912#64 + BitVec.ofNat 64 (640 + 8 * i.val + j.val) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega,
    address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show fr + BitVec.ofNat 64 (1552 + 8 * i.val + j.val) =
      fr + 1248#64 + BitVec.ofNat 64 (304 + 8 * i.val + j.val) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega,
    address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

set_option maxRecDepth 8192 in
private theorem encoderSave_keepsCell (s : CPU) (p : Addr)
    (away : 104 ≤ (p - savedBase s).toNat) :
    (encodeSaved s).mem.cells p = s.mem.cells p := by
  rw [encoderSaved_cells]
  exact writeWords_outside _ _ _ 13 p away

private theorem composeCellPreservation (p : Addr) (initial called saved stored returned : CPU)
    (call : called.mem = initial.mem) (before : saved.mem.cells p = called.mem.cells p)
    (body : stored.mem.cells p = saved.mem.cells p) (ret : returned.mem = stored.mem) :
    returned.mem.cells p = initial.mem.cells p :=
  (congrArg (fun mem => mem.cells p) ret).trans
    (body.trans (before.trans (congrArg (fun mem => mem.cells p) call)))

attribute [local irreducible] reboundEncodeEntry encodeStored encodeReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem reboundEncoder_keepsRootSaveCells (s parent : CPU)
    (d : ReboundEncoderView s (reboundEncodeEntry parent))
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (layout : EncoderBodyFlow (reboundEncodeEntry parent))
    (powerEven : (encodePowerEntry (reboundEncodeEntry parent)).pc.toNat % 2 = 0)
    (xEven : ((encodeXEntry (reboundEncodeEntry parent)).reg 1#5).toNat % 2 = 0)
    (yEven : ((encodeYEntry (reboundEncodeEntry parent)).reg 1#5).toNat % 2 = 0)
    (i : Fin 13) (j : Fin 8) :
    let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    (encodeReturned (reboundEncodeEntry parent)).mem.cells p = parent.mem.cells p := by
  let enc := reboundEncodeEntry parent
  let frame := s.reg 2#5 - 1664#64
  let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
  have addr : p = frame + BitVec.ofNat 64 (1552 + 8 * i.val + j.val) := rootEncoderSlot _ i j
  have bounds := rootEncoderSlotBounds frame i j
  have locals := reboundEncoderStackFloor d.stack
  have stores : savedBase enc = frame + 1248#64 := by
    have eq : savedBase enc = reservedStack enc 96 + 96#64 := by
      unfold savedBase reservedStack
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [eq, locals, BitVec.add_assoc]
    rfl
  have body : 336 ≤ (p - (reservedStack enc 96 - 240#64)).toNat := by rw [addr, locals]; exact bounds.1
  have saves : 104 ≤ (p - savedBase enc).toNat := by rw [addr, stores]; exact bounds.2
  have inside : (stackAllocation .rvLinux (s.reg 2#5)).Contains p := by
    rw [addr]
    exact caller_region_contains_offset _ geometry.stackValid _ (by
      change 1552 + 8 * i.val + j.val < 1664
      have hi := i.isLt
      have hj := j.isLt
      omega)
  have output : 32 ≤ (p - enc.reg 10#5).toNat := by
    rw [show enc.reg 10#5 = _ from d.dest]
    exact stackOutsideSpan p (s.reg 11#5) 32 (outputRegion (s.reg 11#5)) geometry.outputValid 0
      (by change 0 + 32 ≤ 32; decide) (by simp [outputRegion]) (fun h => geometry.stackOutput p ⟨inside, h⟩)
  have geom := reboundEncodeBounds d.stack d.point d.dest geometry
  have operands := encoderOperands_fromFlow enc layout
  have power := encoderPowerGeometry enc layout operands geom.point
  have kept := encoderFrameCell enc layout geom operands power powerEven xEven yEven p body output
  exact composeCellPreservation p parent enc (encodeSaved enc) (encodeStored enc)
    (encodeReturned (reboundEncodeEntry parent)) (reboundEncode_arguments parent).2.2.2.1 (encoderSave_keepsCell enc p saves) kept
    (rootEncoderReturn_memory enc)

end Crypto.Ed25519.PublicKey.RISCV64
