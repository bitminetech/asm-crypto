import Proofs.KzgBatchInverse.RISCVRights

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)




open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)

open Crypto.X25519.Invert.RISCV64 (DataGrants dataGrants_append)
open Crypto.ARM64.Imported (canRead_write64 canWrite_write64)

theorem word_grants (k : Transfer) (s : CPU) (off : Addr)
    (r : (Access.read (k.source (s.reg 2#5) + off) .double).permitted s.mem = true)
    (w : (Access.write (k.dest (s.reg 2#5) (s.reg 22#5) + off) .double).permitted s.mem = true) :
    DataGrants (oneWord k off) s := by
  cases k <;> simp (config := {decide := true}) [DataGrants,oneWord,Transfer.source,Transfer.dest,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,BitVec.add_assoc] at r w ⊢ <;> exact ⟨r,w⟩

theorem moved_read (k : Transfer) (s : CPU) (off p : Addr)
    (r : (Access.read p .double).permitted s.mem = true) :
    (Access.read p .double).permitted (moved k s off).mem = true := by
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true] at r ⊢
  exact ⟨r.1,canRead_write64 _ _ _ _ _ r.2⟩

theorem moved_write (k : Transfer) (s : CPU) (off p : Addr)
    (w : (Access.write p .double).permitted s.mem = true) :
    (Access.write p .double).permitted (moved k s off).mem = true := by
  simpa only [moved,Access.permitted,canWrite_write64] using w

def Rights (k : Transfer) (s : CPU) : Prop :=
  ∀ j < 4, (Access.read (k.source (s.reg 2#5) + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true ∧
    (Access.write (k.dest (s.reg 2#5) (s.reg 22#5) + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true

theorem Rights.advance {k : Transfer} {s : CPU} (h : Rights k s) (off : Addr) :
    Rights k (execute (oneWord k off) s) := by
  rw [move_effect]
  have sp : (moved k s off).reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [moved,CPU.reg,CPU.put]
  have dst : (moved k s off).reg 22#5 = s.reg 22#5 := by
    simp (config := {decide := true}) [moved,CPU.reg,CPU.put]
  intro j hj
  rw [sp,dst]
  exact ⟨moved_read k s off _ (h j hj).1,moved_write k s off _ (h j hj).2⟩

theorem Rights.at_word {k : Transfer} {s : CPU} (h : Rights k s) (j : Nat) (hj : j < 4) :
    DataGrants (oneWord k (BitVec.ofNat 64 (8*j))) s :=
  word_grants _ _ _ (h j hj).1 (h j hj).2

theorem block_grants (k : Transfer) (s : CPU)
    (r : ∀ j < 4, (Access.read (k.source (s.reg 2#5) + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true)
    (w : ∀ j < 4, (Access.write (k.dest (s.reg 2#5) (s.reg 22#5) + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true) :
    DataGrants (copyBlock k) s := by
  have a : Rights k s := fun j hj => ⟨r j hj,w j hj⟩
  have b := a.advance 0#64
  have c := b.advance 8#64
  have d := c.advance 16#64
  simp only [copyBlock,dataGrants_append,append_ops]
  exact ⟨⟨⟨a.at_word 0 (by decide),b.at_word 1 (by decide)⟩,
    c.at_word 2 (by decide)⟩,d.at_word 3 (by decide)⟩

end Crypto.Kzg.BatchInverse.RISCV64
