import Proofs.Secp256k1Verify.ARMSetup

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Sign.ARM64 (storeWords store_public store_effect reduction reduction_public reduction_effect)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open ECDH.ARM64 (Reads)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

attribute [local irreducible] runDecoded decodedEvents
variable {base d} {s t : State} {q : PointMul.Point}

theorem Setup.oneSlot (h : Setup base d q 0 316 s) :
    Walk base s (decodedEvents storeOne s) (runDecoded storeOne s) 4 ∧
    Setup base d q 1 332 (runDecoded storeOne s) := by
  have eff := one_effect s (h.context.write_slot 768 (by decide))
  have reg : Saved s (runDecoded storeOne s) := ⟨eff.stack,eff.saved 20 (by decide),
    eff.saved 21 (by decide),
    eff.saved 22 (by decide),
    eff.saved 26 (by decide),
    eff.saved 23 (by decide),
    eff.saved 18 (by decide),eff.live.trans h.live⟩
  have replay : LinkedExecution (program base) s (decodedEvents storeOne s) (runDecoded storeOne s) := by
    obtain ⟨_,path⟩ := fragment_replay oneSlot_checked h.pc h.context.point.code reg.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted oneSlot_checked)
  have put : Sign.Stored s.mem (runDecoded storeOne s).mem (s.sp + 768#64) 1 := by
    rw [eff.memory]
    exact put_one _ _
  refine h.place (by decide) reg (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay
    (by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length];decide +kernel) put.outside ?_ ?_
  · exact put.value
  · intro impossible;omega

theorem Setup.pair_one (h : Setup base d q 0 316 s) (g : Setup base d q 0 316 t)
    (sp : s.sp = t.sp) :
    ∃ v w ev, Walk base s ev v 4 ∧ Walk base t ev w 4 ∧
      Setup base d q 1 332 v ∧ Setup base d q 1 332 w := by
  obtain ⟨p,f⟩ := h.oneSlot
  obtain ⟨l,k⟩ := g.oneSlot
  have eq : (decodedEvents storeOne s) = (decodedEvents storeOne t) :=
    one_public (h.pc.trans g.pc.symm) sp
      (h.context.write_slot 768 (by decide)) (g.context.write_slot 768 (by decide))
  refine ⟨_,_,_,p,?_,f,k⟩
  rw [eq]
  exact l

theorem Setup.address_square (h : Setup base d q 1 332 s) :
    literalPtr s .square = base + 4688#64 + BitVec.ofNat 64 176 := by
  change s.readReg64 .x26 + 72#64 = _
  rw [h.pool,BitVec.add_assoc,BitVec.add_assoc];rfl

theorem Setup.read_square (h : Setup base d q 1 332 s) :
    Reads s.mem (literalPtr s .square) := by
  rw [h.address_square]
  exact h.grants.table 176 (by decide) (by decide)

theorem Setup.squareSlot (h : Setup base d q 1 332 s) :
    Walk base s (decodedEvents (loadLiteral .square) s) (runDecoded (loadLiteral .square) s) 7 ∧
    Setup base d q 2 360 (runDecoded (loadLiteral .square) s) := by
  have eff := literal_effect .square s h.read_square (h.context.write_slot 800 (by decide))
  have reg : Saved s (runDecoded (loadLiteral .square) s) := ⟨eff.stack,eff.saved 20 (by decide),
    eff.saved 21 (by decide),
    eff.saved 22 (by decide),
    eff.saved 26 (by decide),
    eff.saved 23 (by decide),
    eff.saved 18 (by decide),eff.live.trans h.live⟩
  have replay : LinkedExecution (program base) s (decodedEvents (loadLiteral .square) s) (runDecoded (loadLiteral .square) s) := by
    obtain ⟨_,path⟩ := fragment_replay squareSlot_checked h.pc h.context.point.code reg.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted squareSlot_checked)
  have put := eff.relocated
  have val := put.limbs
  rw [h.address_square] at val
  refine h.place (by decide) reg (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay
    (by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length];decide +kernel) put.outside ?_ ?_
  · exact (congrArg Crypto.P256.ModAdd.Words.value val).trans h.grants.data.literals.square
  · intro impossible;omega

theorem Setup.pair_square (h : Setup base d q 1 332 s) (g : Setup base d q 1 332 t)
    (sp : s.sp = t.sp) :
    ∃ v w ev, Walk base s ev v 7 ∧ Walk base t ev w 7 ∧
      Setup base d q 2 360 v ∧ Setup base d q 2 360 w := by
  obtain ⟨p,f⟩ := h.squareSlot
  obtain ⟨l,k⟩ := g.squareSlot
  have eq : (decodedEvents (loadLiteral .square) s) = (decodedEvents (loadLiteral .square) t) :=
    literal_public .square (h.pc.trans g.pc.symm) sp (h.pool.trans g.pool.symm)
      (by intro none;cases none) h.read_square g.read_square
      (h.context.write_slot 800 (by decide)) (g.context.write_slot 800 (by decide))
  refine ⟨_,_,_,p,?_,f,k⟩
  rw [eq]
  exact l

theorem Setup.address_x (h : Setup base d q 2 360 s) :
    literalPtr s .x = base + 4688#64 + BitVec.ofNat 64 208 := by
  change s.pc + 4536#64 + 0#64 = _
  rw [h.pc];simp only [BitVec.add_assoc];rfl

theorem Setup.read_x (h : Setup base d q 2 360 s) :
    Reads s.mem (literalPtr s .x) := by
  rw [h.address_x]
  exact h.grants.table 208 (by decide) (by decide)

theorem Setup.xSlot (h : Setup base d q 2 360 s) :
    Walk base s (decodedEvents (loadLiteral .x) s) (runDecoded (loadLiteral .x) s) 7 ∧
    Setup base d q 3 388 (runDecoded (loadLiteral .x) s) := by
  have eff := literal_effect .x s h.read_x (h.context.write_slot 96 (by decide))
  have reg : Saved s (runDecoded (loadLiteral .x) s) := ⟨eff.stack,eff.saved 20 (by decide),
    eff.saved 21 (by decide),
    eff.saved 22 (by decide),
    eff.saved 26 (by decide),
    eff.saved 23 (by decide),
    eff.saved 18 (by decide),eff.live.trans h.live⟩
  have replay : LinkedExecution (program base) s (decodedEvents (loadLiteral .x) s) (runDecoded (loadLiteral .x) s) := by
    obtain ⟨_,path⟩ := fragment_replay xSlot_checked h.pc h.context.point.code reg.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted xSlot_checked)
  have put := eff.relocated
  have val := put.limbs
  rw [h.address_x] at val
  refine h.place (by decide) reg (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay
    (by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length];decide +kernel) put.outside ?_ ?_
  · exact (congrArg Crypto.P256.ModAdd.Words.value val).trans h.grants.data.literals.x
  · intro _;rw [eff.next rfl];change s.pc + 4536#64 = _;rw [h.pc,BitVec.add_assoc];rfl

theorem Setup.pair_x (h : Setup base d q 2 360 s) (g : Setup base d q 2 360 t)
    (sp : s.sp = t.sp) :
    ∃ v w ev, Walk base s ev v 7 ∧ Walk base t ev w 7 ∧
      Setup base d q 3 388 v ∧ Setup base d q 3 388 w := by
  obtain ⟨p,f⟩ := h.xSlot
  obtain ⟨l,k⟩ := g.xSlot
  have eq : (decodedEvents (loadLiteral .x) s) = (decodedEvents (loadLiteral .x) t) :=
    literal_public .x (h.pc.trans g.pc.symm) sp (h.pool.trans g.pool.symm)
      (by intro none;cases none) h.read_x g.read_x
      (h.context.write_slot 96 (by decide)) (g.context.write_slot 96 (by decide))
  refine ⟨_,_,_,p,?_,f,k⟩
  rw [eq]
  exact l

theorem Setup.address_y (h : Setup base d q 3 388 s) :
    literalPtr s .y = base + 4688#64 + BitVec.ofNat 64 240 := by
  change s.readReg64 .x17 + 32#64 = _
  rw [h.xy rfl,BitVec.add_assoc,BitVec.add_assoc];rfl

theorem Setup.read_y (h : Setup base d q 3 388 s) :
    Reads s.mem (literalPtr s .y) := by
  rw [h.address_y]
  exact h.grants.table 240 (by decide) (by decide)

theorem Setup.ySlot (h : Setup base d q 3 388 s) :
    Walk base s (decodedEvents (loadLiteral .y) s) (runDecoded (loadLiteral .y) s) 6 ∧
    Setup base d q 4 412 (runDecoded (loadLiteral .y) s) := by
  have eff := literal_effect .y s h.read_y (h.context.write_slot 128 (by decide))
  have reg : Saved s (runDecoded (loadLiteral .y) s) := ⟨eff.stack,eff.saved 20 (by decide),
    eff.saved 21 (by decide),
    eff.saved 22 (by decide),
    eff.saved 26 (by decide),
    eff.saved 23 (by decide),
    eff.saved 18 (by decide),eff.live.trans h.live⟩
  have replay : LinkedExecution (program base) s (decodedEvents (loadLiteral .y) s) (runDecoded (loadLiteral .y) s) := by
    obtain ⟨_,path⟩ := fragment_replay ySlot_checked h.pc h.context.point.code reg.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted ySlot_checked)
  have put := eff.relocated
  have val := put.limbs
  rw [h.address_y] at val
  refine h.place (by decide) reg (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay
    (by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length];decide +kernel) put.outside ?_ ?_
  · exact (congrArg Crypto.P256.ModAdd.Words.value val).trans h.grants.data.literals.y
  · intro impossible;omega

theorem Setup.pair_y (h : Setup base d q 3 388 s) (g : Setup base d q 3 388 t)
    (sp : s.sp = t.sp) :
    ∃ v w ev, Walk base s ev v 6 ∧ Walk base t ev w 6 ∧
      Setup base d q 4 412 v ∧ Setup base d q 4 412 w := by
  obtain ⟨p,f⟩ := h.ySlot
  obtain ⟨l,k⟩ := g.ySlot
  have eq : (decodedEvents (loadLiteral .y) s) = (decodedEvents (loadLiteral .y) t) :=
    literal_public .y (h.pc.trans g.pc.symm) sp (h.pool.trans g.pool.symm)
      (fun _ => (h.xy rfl).trans (g.xy rfl).symm) h.read_y g.read_y
      (h.context.write_slot 128 (by decide)) (g.context.write_slot 128 (by decide))
  refine ⟨_,_,_,p,?_,f,k⟩
  rw [eq]
  exact l

theorem Setup.address_z (h : Setup base d q 4 412 s) :
    literalPtr s .z = base + 4688#64 + BitVec.ofNat 64 40 := by
  change s.pc + 4276#64 + 40#64 = _
  rw [h.pc];simp only [BitVec.add_assoc];rfl

theorem Setup.read_z (h : Setup base d q 4 412 s) :
    Reads s.mem (literalPtr s .z) := by
  rw [h.address_z]
  exact h.grants.table 40 (by decide) (by decide)

theorem Setup.zSlot (h : Setup base d q 4 412 s) :
    Walk base s (decodedEvents (loadLiteral .z) s) (runDecoded (loadLiteral .z) s) 7 ∧
    Setup base d q 5 440 (runDecoded (loadLiteral .z) s) := by
  have eff := literal_effect .z s h.read_z (h.context.write_slot 160 (by decide))
  have reg : Saved s (runDecoded (loadLiteral .z) s) := ⟨eff.stack,eff.saved 20 (by decide),
    eff.saved 21 (by decide),
    eff.saved 22 (by decide),
    eff.saved 26 (by decide),
    eff.saved 23 (by decide),
    eff.saved 18 (by decide),eff.live.trans h.live⟩
  have replay : LinkedExecution (program base) s (decodedEvents (loadLiteral .z) s) (runDecoded (loadLiteral .z) s) := by
    obtain ⟨_,path⟩ := fragment_replay zSlot_checked h.pc h.context.point.code reg.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted zSlot_checked)
  have put := eff.relocated
  have val := put.limbs
  rw [h.address_z] at val
  refine h.place (by decide) reg (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay
    (by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length];decide +kernel) put.outside ?_ ?_
  · exact (congrArg Crypto.P256.ModAdd.Words.value val).trans h.grants.data.literals.z
  · intro impossible;omega

theorem Setup.pair_z (h : Setup base d q 4 412 s) (g : Setup base d q 4 412 t)
    (sp : s.sp = t.sp) :
    ∃ v w ev, Walk base s ev v 7 ∧ Walk base t ev w 7 ∧
      Setup base d q 5 440 v ∧ Setup base d q 5 440 w := by
  obtain ⟨p,f⟩ := h.zSlot
  obtain ⟨l,k⟩ := g.zSlot
  have eq : (decodedEvents (loadLiteral .z) s) = (decodedEvents (loadLiteral .z) t) :=
    literal_public .z (h.pc.trans g.pc.symm) sp (h.pool.trans g.pool.symm)
      (by intro none;cases none) h.read_z g.read_z
      (h.context.write_slot 160 (by decide)) (g.context.write_slot 160 (by decide))
  refine ⟨_,_,_,p,?_,f,k⟩
  rw [eq]
  exact l

end Crypto.Secp256k1.Verify.ARM64
