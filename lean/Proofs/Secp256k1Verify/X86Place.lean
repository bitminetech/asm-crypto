import Proofs.Secp256k1Verify.X86Setup

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Sign.X86_64 (storeWords store_public store_effect reduction reduction_public reduction_effect Allowed store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

attribute [local irreducible] runOps parentTrace
variable {base a b d} {s t : Cpu} {q : PointMul.Point}

theorem Setup.oneSlot (h : Setup base a d q 0 390 s) :
    Walk base a s (parentTrace storeOne s) (runOps storeOne s) 4 ∧
    Setup base a d q 1 438 (runOps storeOne s) := by
  have eff := one_effect s h.live
  have reg : Saved s (runOps storeOne s) := by
    constructor <;> first | rw [eff.regs] | exact eff.live
  have replay : LinkedReplay (family base) a s (parentTrace storeOne s) (runOps storeOne s) := by
    exact fragment_replay oneSlot_checked h.pc h.context.point.code.loaded h.context.point.code.rights
      (one_grants h.live (h.context.write_slot 768 (by decide))) reg.live
  have put : Sign.Stored (byteView s.mem) (byteView (runOps storeOne s).mem) (s.regs.get .rsp + 768#64) 1 := by
    rw [eff.memory]
    exact put_one _ _
  refine h.place (by decide) reg (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay
    (by rw [ECDH.X86_64.parent_trace_length];decide +kernel) put.outside ?_ ?_
  · exact put.value
  · intro impossible;omega

theorem Setup.pair_one (h : Setup base a d q 0 390 s) (g : Setup base b d q 0 390 t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ v w ev, Walk base a s ev v 4 ∧ Walk base b t ev w 4 ∧
      Setup base a d q 1 438 v ∧ Setup base b d q 1 438 w := by
  obtain ⟨p,f⟩ := h.oneSlot
  obtain ⟨l,k⟩ := g.oneSlot
  have eq : (parentTrace storeOne s) = (parentTrace storeOne t) :=
    one_public (h.pc.trans g.pc.symm) sp h.live g.live
  refine ⟨_,_,_,p,?_,f,k⟩
  rw [eq]
  exact l

theorem Setup.address_square (h : Setup base a d q 1 438 s) :
    literalPtr s .square = base + 6088#64 + BitVec.ofNat 64 176 := by
  change s.regs.get .r15 + 72#64 = _
  rw [h.pool,BitVec.add_assoc,BitVec.add_assoc];rfl

theorem Setup.read_square (h : Setup base a d q 1 438 s) :
    Allowed a false (literalPtr s .square) := by
  rw [h.address_square]
  exact h.grants.table 176 (by decide) (by decide)

theorem Setup.squareSlot (h : Setup base a d q 1 438 s) :
    Walk base a s (parentTrace (loadLiteral .square) s) (runOps (loadLiteral .square) s) 8 ∧
    Setup base a d q 2 486 (runOps (loadLiteral .square) s) := by
  have eff := literal_effect .square s h.live
  have reg : Saved s (runOps (loadLiteral .square) s) := ⟨eff.stack,eff.saved .r13 (by decide) (by decide),
    eff.saved .r14 (by decide) (by decide),
    eff.saved .rbx (by decide) (by decide),
    eff.saved .r15 (by decide) (by decide),
    eff.saved .rbp (by decide) (by decide),eff.live⟩
  have replay : LinkedReplay (family base) a s (parentTrace (loadLiteral .square) s) (runOps (loadLiteral .square) s) := by
    exact fragment_replay squareSlot_checked h.pc h.context.point.code.loaded h.context.point.code.rights
      (literal_grants .square h.live (h.context.write_slot 800 (by decide)) h.read_square) reg.live
  have put := eff.relocated (by
    rw [h.address_square]
    exact table_separate (off := 800) h.context.point.mul.window.toSpace h.grants.data.tableClear (by decide) (by decide))
  have val := put.limbs
  rw [h.address_square] at val
  refine h.place (by decide) reg (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay
    (by rw [ECDH.X86_64.parent_trace_length];decide +kernel) put.outside ?_ ?_
  · exact (congrArg Crypto.P256.ModAdd.Words.value val).trans h.grants.data.literals.square
  · intro impossible;omega

theorem Setup.pair_square (h : Setup base a d q 1 438 s) (g : Setup base b d q 1 438 t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ v w ev, Walk base a s ev v 8 ∧ Walk base b t ev w 8 ∧
      Setup base a d q 2 486 v ∧ Setup base b d q 2 486 w := by
  obtain ⟨p,f⟩ := h.squareSlot
  obtain ⟨l,k⟩ := g.squareSlot
  have eq : (parentTrace (loadLiteral .square) s) = (parentTrace (loadLiteral .square) t) :=
    literal_public .square (h.pc.trans g.pc.symm) sp (h.pool.trans g.pool.symm)
      (by intro none;cases none) h.live g.live
  refine ⟨_,_,_,p,?_,f,k⟩
  rw [eq]
  exact l

theorem Setup.address_x (h : Setup base a d q 2 486 s) :
    literalPtr s .x = base + 6088#64 + BitVec.ofNat 64 208 := by
  change s.rip + 5810#64 + 0#64 = _
  rw [h.pc];simp only [BitVec.add_assoc];rfl

theorem Setup.read_x (h : Setup base a d q 2 486 s) :
    Allowed a false (literalPtr s .x) := by
  rw [h.address_x]
  exact h.grants.table 208 (by decide) (by decide)

theorem Setup.xSlot (h : Setup base a d q 2 486 s) :
    Walk base a s (parentTrace (loadLiteral .x) s) (runOps (loadLiteral .x) s) 9 ∧
    Setup base a d q 3 528 (runOps (loadLiteral .x) s) := by
  have eff := literal_effect .x s h.live
  have reg : Saved s (runOps (loadLiteral .x) s) := ⟨eff.stack,eff.saved .r13 (by decide) (by decide),
    eff.saved .r14 (by decide) (by decide),
    eff.saved .rbx (by decide) (by decide),
    eff.saved .r15 (by decide) (by decide),
    eff.saved .rbp (by decide) (by decide),eff.live⟩
  have replay : LinkedReplay (family base) a s (parentTrace (loadLiteral .x) s) (runOps (loadLiteral .x) s) := by
    exact fragment_replay xSlot_checked h.pc h.context.point.code.loaded h.context.point.code.rights
      (literal_grants .x h.live (h.context.write_slot 96 (by decide)) h.read_x) reg.live
  have put := eff.relocated (by
    rw [h.address_x]
    exact table_separate (off := 96) h.context.point.mul.window.toSpace h.grants.data.tableClear (by decide) (by decide))
  have val := put.limbs
  rw [h.address_x] at val
  refine h.place (by decide) reg (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay
    (by rw [ECDH.X86_64.parent_trace_length];decide +kernel) put.outside ?_ ?_
  · exact (congrArg Crypto.P256.ModAdd.Words.value val).trans h.grants.data.literals.x
  · intro _;rw [eff.next rfl];change s.rip + 5810#64 = _;rw [h.pc,BitVec.add_assoc];rfl

theorem Setup.pair_x (h : Setup base a d q 2 486 s) (g : Setup base b d q 2 486 t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ v w ev, Walk base a s ev v 9 ∧ Walk base b t ev w 9 ∧
      Setup base a d q 3 528 v ∧ Setup base b d q 3 528 w := by
  obtain ⟨p,f⟩ := h.xSlot
  obtain ⟨l,k⟩ := g.xSlot
  have eq : (parentTrace (loadLiteral .x) s) = (parentTrace (loadLiteral .x) t) :=
    literal_public .x (h.pc.trans g.pc.symm) sp (h.pool.trans g.pool.symm)
      (by intro none;cases none) h.live g.live
  refine ⟨_,_,_,p,?_,f,k⟩
  rw [eq]
  exact l

theorem Setup.address_y (h : Setup base a d q 3 528 s) :
    literalPtr s .y = base + 6088#64 + BitVec.ofNat 64 240 := by
  change s.regs.get .rdx + 32#64 = _
  rw [h.xy rfl,BitVec.add_assoc,BitVec.add_assoc];rfl

theorem Setup.read_y (h : Setup base a d q 3 528 s) :
    Allowed a false (literalPtr s .y) := by
  rw [h.address_y]
  exact h.grants.table 240 (by decide) (by decide)

theorem Setup.ySlot (h : Setup base a d q 3 528 s) :
    Walk base a s (parentTrace (loadLiteral .y) s) (runOps (loadLiteral .y) s) 8 ∧
    Setup base a d q 4 576 (runOps (loadLiteral .y) s) := by
  have eff := literal_effect .y s h.live
  have reg : Saved s (runOps (loadLiteral .y) s) := ⟨eff.stack,eff.saved .r13 (by decide) (by decide),
    eff.saved .r14 (by decide) (by decide),
    eff.saved .rbx (by decide) (by decide),
    eff.saved .r15 (by decide) (by decide),
    eff.saved .rbp (by decide) (by decide),eff.live⟩
  have replay : LinkedReplay (family base) a s (parentTrace (loadLiteral .y) s) (runOps (loadLiteral .y) s) := by
    exact fragment_replay ySlot_checked h.pc h.context.point.code.loaded h.context.point.code.rights
      (literal_grants .y h.live (h.context.write_slot 128 (by decide)) h.read_y) reg.live
  have put := eff.relocated (by
    rw [h.address_y]
    exact table_separate (off := 128) h.context.point.mul.window.toSpace h.grants.data.tableClear (by decide) (by decide))
  have val := put.limbs
  rw [h.address_y] at val
  refine h.place (by decide) reg (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay
    (by rw [ECDH.X86_64.parent_trace_length];decide +kernel) put.outside ?_ ?_
  · exact (congrArg Crypto.P256.ModAdd.Words.value val).trans h.grants.data.literals.y
  · intro impossible;omega

theorem Setup.pair_y (h : Setup base a d q 3 528 s) (g : Setup base b d q 3 528 t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ v w ev, Walk base a s ev v 8 ∧ Walk base b t ev w 8 ∧
      Setup base a d q 4 576 v ∧ Setup base b d q 4 576 w := by
  obtain ⟨p,f⟩ := h.ySlot
  obtain ⟨l,k⟩ := g.ySlot
  have eq : (parentTrace (loadLiteral .y) s) = (parentTrace (loadLiteral .y) t) :=
    literal_public .y (h.pc.trans g.pc.symm) sp (h.pool.trans g.pool.symm)
      (fun _ => (h.xy rfl).trans (g.xy rfl).symm) h.live g.live
  refine ⟨_,_,_,p,?_,f,k⟩
  rw [eq]
  exact l

theorem Setup.address_z (h : Setup base a d q 4 576 s) :
    literalPtr s .z = base + 6088#64 + BitVec.ofNat 64 40 := by
  change s.rip + 5512#64 + 40#64 = _
  rw [h.pc];simp only [BitVec.add_assoc];rfl

theorem Setup.read_z (h : Setup base a d q 4 576 s) :
    Allowed a false (literalPtr s .z) := by
  rw [h.address_z]
  exact h.grants.table 40 (by decide) (by decide)

theorem Setup.zSlot (h : Setup base a d q 4 576 s) :
    Walk base a s (parentTrace (loadLiteral .z) s) (runOps (loadLiteral .z) s) 9 ∧
    Setup base a d q 5 631 (runOps (loadLiteral .z) s) := by
  have eff := literal_effect .z s h.live
  have reg : Saved s (runOps (loadLiteral .z) s) := ⟨eff.stack,eff.saved .r13 (by decide) (by decide),
    eff.saved .r14 (by decide) (by decide),
    eff.saved .rbx (by decide) (by decide),
    eff.saved .r15 (by decide) (by decide),
    eff.saved .rbp (by decide) (by decide),eff.live⟩
  have replay : LinkedReplay (family base) a s (parentTrace (loadLiteral .z) s) (runOps (loadLiteral .z) s) := by
    exact fragment_replay zSlot_checked h.pc h.context.point.code.loaded h.context.point.code.rights
      (literal_grants .z h.live (h.context.write_slot 160 (by decide)) h.read_z) reg.live
  have put := eff.relocated (by
    rw [h.address_z]
    exact table_separate (off := 160) h.context.point.mul.window.toSpace h.grants.data.tableClear (by decide) (by decide))
  have val := put.limbs
  rw [h.address_z] at val
  refine h.place (by decide) reg (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay
    (by rw [ECDH.X86_64.parent_trace_length];decide +kernel) put.outside ?_ ?_
  · exact (congrArg Crypto.P256.ModAdd.Words.value val).trans h.grants.data.literals.z
  · intro impossible;omega

theorem Setup.pair_z (h : Setup base a d q 4 576 s) (g : Setup base b d q 4 576 t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ v w ev, Walk base a s ev v 9 ∧ Walk base b t ev w 9 ∧
      Setup base a d q 5 631 v ∧ Setup base b d q 5 631 w := by
  obtain ⟨p,f⟩ := h.zSlot
  obtain ⟨l,k⟩ := g.zSlot
  have eq : (parentTrace (loadLiteral .z) s) = (parentTrace (loadLiteral .z) t) :=
    literal_public .z (h.pc.trans g.pc.symm) sp (h.pool.trans g.pool.symm)
      (by intro none;cases none) h.live g.live
  refine ⟨_,_,_,p,?_,f,k⟩
  rw [eq]
  exact l

end Crypto.Secp256k1.Verify.X86_64
