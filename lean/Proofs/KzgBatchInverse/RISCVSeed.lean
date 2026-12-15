import Proofs.KzgBatchInverse.RISCVEntryTrace

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
variable {c : Context} {s t : CPU}
open Crypto.X25519.Invert.RISCV64 (DataGrants dataGrants_append)
open Crypto.ARM64.Imported (canWrite_write64 canRead_write64)

theorem Ready.unitRead (h : Ready c s) (j : Nat) (hj : j < 4) :
    (Access.read (c.one.base + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true := by
  have align : c.one.base.toNat % 8 = 0 := by rw [← literal_at];exact h.tables.oneAligned
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,caller_region_read _ _ h.oneValid h.oneRead (8*j) 8 (by change 8*j+8 ≤ 32;omega)⟩
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem copy_grants (s : CPU)
    (r : ∀ j < 4, (Access.read (s.reg 29#5 + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true)
    (w : ∀ j < 4, (Access.write (s.reg 2#5 + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true) :
    DataGrants (copyOne ++ clear) s := by
  have r0 := r 0 (by decide)
  have r1 := r 1 (by decide)
  have r2 := r 2 (by decide)
  have r3 := r 3 (by decide)
  have w0 := w 0 (by decide)
  have w1 := w 1 (by decide)
  have w2 := w 2 (by decide)
  have w3 := w 3 (by decide)
  simp (config := {decide := true}) [Crypto.RISCV64.Width.store,copyOne,copyWord,clear,DataGrants,Access.permitted,canWrite_write64,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write] at r0 r1 r2 r3 w0 w1 w2 w3 ⊢
  refine ⟨r0,w0,⟨r1.1,?_⟩,w1,⟨r2.1,?_⟩,w2,⟨r3.1,?_⟩,w3⟩
  · exact canRead_write64 _ _ _ _ _ r1.2
  · exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ r2.2)
  · exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ r3.2))

theorem Ready.literalGrants (h : Ready c s) (b : Begun c s) : DataGrants setup s := by
  have a : (selected s).reg 29#5 = oneAddress c.base := by
    simp (config := {decide := true}) [selected,CPU.reg,CPU.put,CPU.advance,b.pc,BitVec.add_assoc,
      oneAddress,Image.riscvOneDelta]
  have sp : (selected s).reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [selected,CPU.reg,CPU.put,CPU.advance]
  rw [setup_bytes,List.append_assoc,dataGrants_append,select_effect]
  refine ⟨⟨rfl,rfl,rfl,trivial⟩,copy_grants _ ?_ ?_⟩
  · rw [a];exact h.unitRead
  · rw [sp,b.stack];exact h.writable h.layout.product (fun p hp => .inl (h.layout.good.blocks.2.2.2.1 p hp))

theorem Ready.configure (h : Ready c s) (b : Begun c s) :
    Setup c.base s (execute setup s) := by
  exact setup_effect c.base s b.pc h.oneValid (by rw [b.stack];exact h.layout.product.valid)
    (by rw [b.stack];exact h.oneApart)

theorem Ready.seed (h : Ready c s) (b : Begun c s) (k : Setup c.base s t) :
    Stored c.frame.product (view s) (view t) (encodeValue Fr.one) := by
  rw [← h.oneValue]
  unfold view
  rw [k.memory,b.stack]
  exact stored_copy _ _ h.layout.product.valid rfl c.one.base

theorem Active.configure (h : Active c s) (b : Begun c s) :
    c.Path s (observations setup s) (execute setup s) ∧
    Cursor c 0 74 (execute setup s) ∧
    Stored c.frame.product (view s) (view (execute setup s)) (encodeValue Fr.one) := by
  have k := h.ready.configure b
  have path : c.Path s (observations setup s) (execute setup s) :=
    embed_main (fragment_replay (setup_ok c.entry) b.pc h.ready.main h.ready.exec (h.ready.literalGrants b))
  have store := h.ready.seed b k
  have g := h.ready.layout.good.blocks
  exact ⟨path,⟨⟨k.stack.trans b.stack,k.dest.trans b.dest,k.source.trans b.source,
    k.count.trans b.count,k.index⟩,h.stack path store.frame g.2.2.2.1 g.2.2.2.2.2.1,k.pc⟩,store⟩

end Crypto.Kzg.BatchInverse.RISCV64
