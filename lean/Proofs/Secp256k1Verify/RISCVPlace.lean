import Proofs.Secp256k1Verify.RISCVSetup

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Sign.RISCV64 (scalarWords wordsAt)
open Sign.RISCV64 (storeWords store_public store_effect reduction reduction_public reduction_effect Readable store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

attribute [local irreducible] runOps observations
variable {base d} {s t : CPU} {q : PointMul.Point}

theorem Setup.oneSlot (h : Setup base d q 0 1340 s) :
    Walk base s (observations storeOne s) (runOps storeOne s) 5 ∧
    Setup base d q 1 1358 (runOps storeOne s) := by
  have eff := one_effect s
  have reg : Saved s (runOps storeOne s) := ⟨eff.stack,eff.saved 18 (by decide),
    eff.saved 19 (by decide),
    eff.saved 20 (by decide),
    eff.saved 25 (by decide),
    eff.saved 21 (by decide)⟩
  have replay : Replay (program base) s (observations storeOne s) (runOps storeOne s) := by
    exact fragment_replay (oneSlot_checked base) h.pc h.context.point.code h.context.point.exec
      (one_grants (h.context.write_slot 768 (by decide) (by decide)))
  have put : Sign.Stored s.mem (runOps storeOne s).mem (s.reg 2 + 768#64) 1 := by
    rw [eff.memory]
    exact put_one _ _
  refine h.place (by decide) reg (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay
    (by rw [PointMul.RISCV64.observations_length];decide +kernel) put.outside ?_ ?_
  · exact put.value
  · intro impossible;omega

theorem Setup.pair_one (h : Setup base d q 0 1340 s) (g : Setup base d q 0 1340 t)
    (sp : s.reg 2 = t.reg 2) :
    ∃ v w ev, Walk base s ev v 5 ∧ Walk base t ev w 5 ∧
      Setup base d q 1 1358 v ∧ Setup base d q 1 1358 w := by
  obtain ⟨p,f⟩ := h.oneSlot
  obtain ⟨l,k⟩ := g.oneSlot
  have eq : (observations storeOne s) = (observations storeOne t) :=
    one_public (h.pc.trans g.pc.symm) sp
  refine ⟨_,_,_,p,?_,f,k⟩
  rw [eq]
  exact l

theorem Setup.address_square (h : Setup base d q 1 1358 s) :
    literalPtr s .square = base + 6072#64 + BitVec.ofNat 64 176 := by
  change s.reg 25 + 72#64 = _
  rw [h.pool,BitVec.add_assoc,BitVec.add_assoc];rfl

theorem Setup.read_square (h : Setup base d q 1 1358 s) :
    Readable s.mem (literalPtr s .square) := by
  rw [h.address_square]
  exact h.grants.table 176 (by decide) (by decide)

theorem Setup.squareSlot (h : Setup base d q 1 1358 s) :
    Walk base s (observations (loadLiteral .square) s) (runOps (loadLiteral .square) s) 8 ∧
    Setup base d q 2 1390 (runOps (loadLiteral .square) s) := by
  have eff := literal_effect .square s
  have reg : Saved s (runOps (loadLiteral .square) s) := ⟨eff.stack,eff.saved 18 (by decide),
    eff.saved 19 (by decide),
    eff.saved 20 (by decide),
    eff.saved 25 (by decide),
    eff.saved 21 (by decide)⟩
  have replay : Replay (program base) s (observations (loadLiteral .square) s) (runOps (loadLiteral .square) s) := by
    exact fragment_replay (squareSlot_checked base) h.pc h.context.point.code h.context.point.exec
      (literal_grants .square (h.context.write_slot 800 (by decide) (by decide)) h.read_square)
  have put := eff.relocated (by
    rw [h.address_square]
    exact table_separate (off := 800) h.context.point.mul.window.toSpace h.grants.data.tableClear (by decide) (by decide))
  have val := put.limbs
  rw [h.address_square] at val
  refine h.place (by decide) reg (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay
    (by rw [PointMul.RISCV64.observations_length];decide +kernel) put.outside ?_ ?_
  · exact (congrArg Crypto.P256.ModAdd.Words.value val).trans h.grants.data.literals.square
  · intro impossible;omega

theorem Setup.pair_square (h : Setup base d q 1 1358 s) (g : Setup base d q 1 1358 t)
    (sp : s.reg 2 = t.reg 2) :
    ∃ v w ev, Walk base s ev v 8 ∧ Walk base t ev w 8 ∧
      Setup base d q 2 1390 v ∧ Setup base d q 2 1390 w := by
  obtain ⟨p,f⟩ := h.squareSlot
  obtain ⟨l,k⟩ := g.squareSlot
  have eq : (observations (loadLiteral .square) s) = (observations (loadLiteral .square) t) :=
    literal_public .square (h.pc.trans g.pc.symm) sp (h.pool.trans g.pool.symm)
      (by intro none;cases none)
  refine ⟨_,_,_,p,?_,f,k⟩
  rw [eq]
  exact l

theorem Setup.address_x (h : Setup base d q 2 1390 s) :
    literalPtr s .x = base + 6072#64 + BitVec.ofNat 64 208 := by
  change s.pc + 4890#64 + 0#64 = _
  rw [h.pc];simp only [BitVec.add_assoc];rfl

theorem Setup.read_x (h : Setup base d q 2 1390 s) :
    Readable s.mem (literalPtr s .x) := by
  rw [h.address_x]
  exact h.grants.table 208 (by decide) (by decide)

theorem Setup.xSlot (h : Setup base d q 2 1390 s) :
    Walk base s (observations (loadLiteral .x) s) (runOps (loadLiteral .x) s) 10 ∧
    Setup base d q 3 1422 (runOps (loadLiteral .x) s) := by
  have eff := literal_effect .x s
  have reg : Saved s (runOps (loadLiteral .x) s) := ⟨eff.stack,eff.saved 18 (by decide),
    eff.saved 19 (by decide),
    eff.saved 20 (by decide),
    eff.saved 25 (by decide),
    eff.saved 21 (by decide)⟩
  have replay : Replay (program base) s (observations (loadLiteral .x) s) (runOps (loadLiteral .x) s) := by
    exact fragment_replay (xSlot_checked base) h.pc h.context.point.code h.context.point.exec
      (literal_grants .x (h.context.write_slot 96 (by decide) (by decide)) h.read_x)
  have put := eff.relocated (by
    rw [h.address_x]
    exact table_separate (off := 96) h.context.point.mul.window.toSpace h.grants.data.tableClear (by decide) (by decide))
  have val := put.limbs
  rw [h.address_x] at val
  refine h.place (by decide) reg (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay
    (by rw [PointMul.RISCV64.observations_length];decide +kernel) put.outside ?_ ?_
  · exact (congrArg Crypto.P256.ModAdd.Words.value val).trans h.grants.data.literals.x
  · intro _;rw [eff.next rfl];change s.pc + 4890#64 = _;rw [h.pc,BitVec.add_assoc];rfl

theorem Setup.pair_x (h : Setup base d q 2 1390 s) (g : Setup base d q 2 1390 t)
    (sp : s.reg 2 = t.reg 2) :
    ∃ v w ev, Walk base s ev v 10 ∧ Walk base t ev w 10 ∧
      Setup base d q 3 1422 v ∧ Setup base d q 3 1422 w := by
  obtain ⟨p,f⟩ := h.xSlot
  obtain ⟨l,k⟩ := g.xSlot
  have eq : (observations (loadLiteral .x) s) = (observations (loadLiteral .x) t) :=
    literal_public .x (h.pc.trans g.pc.symm) sp (h.pool.trans g.pool.symm)
      (by intro none;cases none)
  refine ⟨_,_,_,p,?_,f,k⟩
  rw [eq]
  exact l

theorem Setup.address_y (h : Setup base d q 3 1422 s) :
    literalPtr s .y = base + 6072#64 + BitVec.ofNat 64 240 := by
  change s.reg 6 + 32#64 = _
  rw [h.xy rfl,BitVec.add_assoc,BitVec.add_assoc];rfl

theorem Setup.read_y (h : Setup base d q 3 1422 s) :
    Readable s.mem (literalPtr s .y) := by
  rw [h.address_y]
  exact h.grants.table 240 (by decide) (by decide)

theorem Setup.ySlot (h : Setup base d q 3 1422 s) :
    Walk base s (observations (loadLiteral .y) s) (runOps (loadLiteral .y) s) 8 ∧
    Setup base d q 4 1446 (runOps (loadLiteral .y) s) := by
  have eff := literal_effect .y s
  have reg : Saved s (runOps (loadLiteral .y) s) := ⟨eff.stack,eff.saved 18 (by decide),
    eff.saved 19 (by decide),
    eff.saved 20 (by decide),
    eff.saved 25 (by decide),
    eff.saved 21 (by decide)⟩
  have replay : Replay (program base) s (observations (loadLiteral .y) s) (runOps (loadLiteral .y) s) := by
    exact fragment_replay (ySlot_checked base) h.pc h.context.point.code h.context.point.exec
      (literal_grants .y (h.context.write_slot 128 (by decide) (by decide)) h.read_y)
  have put := eff.relocated (by
    rw [h.address_y]
    exact table_separate (off := 128) h.context.point.mul.window.toSpace h.grants.data.tableClear (by decide) (by decide))
  have val := put.limbs
  rw [h.address_y] at val
  refine h.place (by decide) reg (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay
    (by rw [PointMul.RISCV64.observations_length];decide +kernel) put.outside ?_ ?_
  · exact (congrArg Crypto.P256.ModAdd.Words.value val).trans h.grants.data.literals.y
  · intro impossible;omega

theorem Setup.pair_y (h : Setup base d q 3 1422 s) (g : Setup base d q 3 1422 t)
    (sp : s.reg 2 = t.reg 2) :
    ∃ v w ev, Walk base s ev v 8 ∧ Walk base t ev w 8 ∧
      Setup base d q 4 1446 v ∧ Setup base d q 4 1446 w := by
  obtain ⟨p,f⟩ := h.ySlot
  obtain ⟨l,k⟩ := g.ySlot
  have eq : (observations (loadLiteral .y) s) = (observations (loadLiteral .y) t) :=
    literal_public .y (h.pc.trans g.pc.symm) sp (h.pool.trans g.pool.symm)
      (fun _ => (h.xy rfl).trans (g.xy rfl).symm)
  refine ⟨_,_,_,p,?_,f,k⟩
  rw [eq]
  exact l

theorem Setup.address_z (h : Setup base d q 4 1446 s) :
    literalPtr s .z = base + 6072#64 + BitVec.ofNat 64 40 := by
  change s.pc + 4626#64 + 40#64 = _
  rw [h.pc];simp only [BitVec.add_assoc];rfl

theorem Setup.read_z (h : Setup base d q 4 1446 s) :
    Readable s.mem (literalPtr s .z) := by
  rw [h.address_z]
  exact h.grants.table 40 (by decide) (by decide)

theorem Setup.zSlot (h : Setup base d q 4 1446 s) :
    Walk base s (observations (loadLiteral .z) s) (runOps (loadLiteral .z) s) 10 ∧
    Setup base d q 5 1478 (runOps (loadLiteral .z) s) := by
  have eff := literal_effect .z s
  have reg : Saved s (runOps (loadLiteral .z) s) := ⟨eff.stack,eff.saved 18 (by decide),
    eff.saved 19 (by decide),
    eff.saved 20 (by decide),
    eff.saved 25 (by decide),
    eff.saved 21 (by decide)⟩
  have replay : Replay (program base) s (observations (loadLiteral .z) s) (runOps (loadLiteral .z) s) := by
    exact fragment_replay (zSlot_checked base) h.pc h.context.point.code h.context.point.exec
      (literal_grants .z (h.context.write_slot 160 (by decide) (by decide)) h.read_z)
  have put := eff.relocated (by
    rw [h.address_z]
    exact table_separate (off := 160) h.context.point.mul.window.toSpace h.grants.data.tableClear (by decide) (by decide))
  have val := put.limbs
  rw [h.address_z] at val
  refine h.place (by decide) reg (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay
    (by rw [PointMul.RISCV64.observations_length];decide +kernel) put.outside ?_ ?_
  · exact (congrArg Crypto.P256.ModAdd.Words.value val).trans h.grants.data.literals.z
  · intro impossible;omega

theorem Setup.pair_z (h : Setup base d q 4 1446 s) (g : Setup base d q 4 1446 t)
    (sp : s.reg 2 = t.reg 2) :
    ∃ v w ev, Walk base s ev v 10 ∧ Walk base t ev w 10 ∧
      Setup base d q 5 1478 v ∧ Setup base d q 5 1478 w := by
  obtain ⟨p,f⟩ := h.zSlot
  obtain ⟨l,k⟩ := g.zSlot
  have eq : (observations (loadLiteral .z) s) = (observations (loadLiteral .z) t) :=
    literal_public .z (h.pc.trans g.pc.symm) sp (h.pool.trans g.pool.symm)
      (by intro none;cases none)
  refine ⟨_,_,_,p,?_,f,k⟩
  rw [eq]
  exact l

end Crypto.Secp256k1.Verify.RISCV64
