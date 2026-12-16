import Proofs.KzgQuotientInDomain.RISCVFill

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64 (Addr)

theorem append_ops (a b : List Op) (s : CPU) : execute (a++b) s = execute b (execute a s) :=
  List.foldl_append ..
theorem block_public (s t : CPU)
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (out : s.reg 9#5 = t.reg 9#5) :
    observations copy s = observations copy t := by
  simp (config := {decide := true}) [CPU.reg] at sp out
  simp (config := {decide := true}) [observations,pair,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,copy_pairs,pc,sp,out,
    Crypto.RISCV64.Width.load,Crypto.RISCV64.Width.store]

theorem block_length (s : CPU) : (observations copy s).length = 8 := by
  rw [copy_pairs];rfl

open Crypto.X25519.Invert.RISCV64 (DataGrants dataGrants_append)
open Crypto.ARM64.Imported (canRead_write64 canWrite_write64)

theorem word_grants (s : CPU) (off : Addr)
    (r : (Access.read (s.reg 2#5 + 32#64 + off) .double).permitted s.mem = true)
    (w : (Access.write (s.reg 9#5 + off) .double).permitted s.mem = true) :
    DataGrants (pair off) s := by
  simp (config := {decide := true}) [DataGrants,pair,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,BitVec.add_assoc] at r w ⊢ <;> exact ⟨r,w⟩

theorem moved_read (s : CPU) (off p : Addr)
    (r : (Access.read p .double).permitted s.mem = true) :
    (Access.read p .double).permitted (moved s off).mem = true := by
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true] at r ⊢
  exact ⟨r.1,canRead_write64 _ _ _ _ _ r.2⟩

theorem moved_write (s : CPU) (off p : Addr)
    (w : (Access.write p .double).permitted s.mem = true) :
    (Access.write p .double).permitted (moved s off).mem = true := by
  simpa only [moved,Access.permitted,canWrite_write64] using w

def Rights (s : CPU) : Prop :=
  ∀ j < 4, (Access.read (s.reg 2#5 + 32#64 + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true ∧
    (Access.write (s.reg 9#5 + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true

theorem Rights.advance {s : CPU} (h : Rights s) (off : Addr) :
    Rights (execute (pair off) s) := by
  rw [pair_effect]
  have sp : (moved s off).reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [moved,CPU.reg,CPU.put]
  have dst : (moved s off).reg 9#5 = s.reg 9#5 := by
    simp (config := {decide := true}) [moved,CPU.reg,CPU.put]
  intro j hj
  rw [sp,dst]
  exact ⟨moved_read s off _ (h j hj).1,moved_write s off _ (h j hj).2⟩

theorem Rights.at_word {s : CPU} (h : Rights s) (j : Nat) (hj : j < 4) :
    DataGrants (pair (BitVec.ofNat 64 (8*j))) s :=
  word_grants _ _ (h j hj).1 (h j hj).2

theorem block_grants (s : CPU)
    (r : ∀ j < 4, (Access.read (s.reg 2#5 + 32#64 + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true)
    (w : ∀ j < 4, (Access.write (s.reg 9#5 + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true) :
    DataGrants copy s := by
  have a : Rights s := fun j hj => ⟨r j hj,w j hj⟩
  have b := a.advance 0#64
  have c := b.advance 8#64
  have d := c.advance 16#64
  simp only [copy_pairs,dataGrants_append,append_ops]
  exact ⟨⟨⟨a.at_word 0 (by decide),b.at_word 1 (by decide)⟩,
    c.at_word 2 (by decide)⟩,d.at_word 3 (by decide)⟩


end Crypto.Kzg.QuotientInDomain.RISCV64
