import Proofs.Secp256k1ECDH.RISCVSerialize
import Proofs.Secp256k1ECDH.RISCVPrepareMul

namespace Crypto.Secp256k1.ECDH.RISCV64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op execute)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open EthLib.Base.ByteOrder (toBE)

set_option maxRecDepth 20000
set_option maxHeartbeats 1100000

def emitWords (off : Addr) : List Reg → List Op
  | [] => []
  | src :: rest => storeWord src off ++ emitWords (off + 8#64) rest

private theorem execute_append (xs ys : List Op) (s : CPU) :
    execute (xs ++ ys) s = execute ys (execute xs s) := by simp only [execute, List.foldl_append]

theorem coordinate_as_words (off : Addr) :
    storeCoordinate off = emitWords off [17, 16, 15, 14] := by
  simp only [storeCoordinate, emitWords, List.append_nil, List.append_assoc, BitVec.add_assoc]
  rfl

theorem store_word_keeps (s : CPU) (src r : Reg) (off : Addr) (h : r ≠ 31#5) :
    (execute (storeWord src off) s).reg r = s.reg r := by
  apply keeps_register
  have octet (i : Nat) : (AES128GHASH.RV64.storeOctetCode src 18#5 31#5 off i).map Op.core =
      [Crypto.X25519.Invert.RISCV64.scalar (.srli 31 src (BitVec.ofNat 6 (56 - 8 * i))) 4,
        Crypto.X25519.Invert.RISCV64.scalar (.store .byte 31 18 (off + BitVec.ofNat 64 i)) 4] := rfl
  have step (i : Nat) : ((AES128GHASH.RV64.storeOctetCode src 18#5 31#5 off i).map Op.core).all
      (fun op => !(op.registerTarget == some r)) = true := by
    rw [octet]
    change (!(some 31#5 == some r) && (!(none == some r) && true)) = true
    simp [Ne.symm h]
  simp only [storeWord, AES128GHASH.RV64.storeOctets, List.map_append, List.all_append, step,
    List.map_nil, List.all_nil, Bool.and_self]

theorem emit_keeps_register (s : CPU) (words : List Reg) (off : Addr) (r : Reg) (h : r ≠ 31#5) :
    (execute (emitWords off words) s).reg r = s.reg r := by
  induction words generalizing s off with
  | nil => rfl
  | cons i rest ih =>
    rw [emitWords, execute_append, ih]
    exact store_word_keeps s i r off h

theorem emit_pc (s : CPU) (rs : List Reg) (off : Addr) (safe : ∀ r ∈ rs, r ≠ 31#5) :
    (execute (emitWords off rs) s).pc = s.pc + BitVec.ofNat 64 (64 * rs.length) := by
  induction rs generalizing s off with
  | nil => simp [emitWords, execute]
  | cons r rest ih =>
    rw [emitWords, execute_append, ih _ _ (fun q seen => safe q (List.mem_cons_of_mem _ seen))]
    rw [(stored_word s r off (safe r List.mem_cons_self)).pc]
    change s.pc + BitVec.ofNat 64 (64 * 1) + BitVec.ofNat 64 (64 * rest.length) =
      s.pc + BitVec.ofNat 64 (64 * (rest.length + 1))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega

def writeArea (s : CPU) (off : Addr) (words : List Reg) : Region :=
  ⟨s.reg 18#5 + off, 8 * words.length⟩

private theorem tail_area (s : CPU) (off : Addr) (src : Reg) (rest : List Reg) :
    writeArea (execute (storeWord src off) s) (off + 8#64) rest =
      regionSlice (writeArea s off (src :: rest)) 8 (8 * rest.length) := by
  unfold writeArea regionSlice
  rw [store_word_keeps _ _ _ _ (by decide), BitVec.add_assoc]

theorem emitWords_outside (s : CPU) (off : Addr) (words : List Reg)
    (valid : (writeArea s off words).Valid) (safe : ∀ r ∈ words, r ≠ 31#5)
    (p : Addr) (apart : ¬(writeArea s off words).Contains p) :
    (execute (emitWords off words) s).mem.cells p = s.mem.cells p := by
  induction words generalizing s off with
  | nil => rfl
  | cons src rest ih =>
    let m := execute (storeWord src off) s
    let span := writeArea s off (src :: rest)
    have tailFit : 8 + 8 * rest.length ≤ span.bytes := by
      change 8 + 8 * rest.length ≤ 8 * (rest.length + 1)
      omega
    have headFit : 0 + 8 ≤ span.bytes := by
      change 8 ≤ 8 * (rest.length + 1)
      omega
    have tail : (writeArea m (off + 8#64) rest).Valid := by
      rw [tail_area]
      exact regionSlice_valid _ _ _ valid tailFit
    have awayTail : ¬(writeArea m (off + 8#64) rest).Contains p := by
      rw [tail_area]
      exact fun seen => apart (regionSlice_inside _ _ _ valid tailFit p seen)
    have head : (regionSlice span 0 8).Valid := regionSlice_valid _ _ _ valid headFit
    have outsideHead : ¬(regionSlice span 0 8).Contains p :=
      fun seen => apart (regionSlice_inside _ _ _ valid headFit p seen)
    have offset := caller_outside_delta _ head p outsideHead
    change 8 ≤ (p - (s.reg 18#5 + off + 0#64)).toNat at offset
    rw [BitVec.add_zero] at offset
    have stay := (stored_word s src off (safe src List.mem_cons_self)).frame p offset
    rw [emitWords, execute_append]
    exact (ih m _ tail (fun r hit => safe r (List.mem_cons_of_mem _ hit)) awayTail).trans stay

theorem emitWords_byte (s : CPU) (off : Addr) (words : List Reg)
    (valid : (writeArea s off words).Valid) (safe : ∀ r ∈ words, r ≠ 31#5) (j : Fin words.length) (i : Fin 8) :
    (execute (emitWords off words) s).mem.read8 (s.reg 18#5 + off + BitVec.ofNat 64 (8 * j.val + i.val)) =
      ((toBE 8 (s.reg words[j.val]).toNat).get i).toBitVec := by
  induction words generalizing s off with
  | nil => exact Fin.elim0 j
  | cons src rest ih =>
    let m := execute (storeWord src off) s
    let span := writeArea s off (src :: rest)
    have tailFit : 8 + 8 * rest.length ≤ span.bytes := by
      change 8 + 8 * rest.length ≤ 8 * (rest.length + 1)
      omega
    have headFit : 0 + 8 ≤ span.bytes := by
      change 8 ≤ 8 * (rest.length + 1)
      omega
    have tail : (writeArea m (off + 8#64) rest).Valid := by
      rw [tail_area]
      exact regionSlice_valid _ _ _ valid tailFit
    have safeTail (r : Reg) (h : r ∈ rest) : r ≠ 31#5 := safe r (List.mem_cons_of_mem _ h)
    rw [emitWords, execute_append]
    cases j using Fin.cases with
    | zero =>
      let address := s.reg 18#5 + off + BitVec.ofNat 64 i.val
      have fits := regionSlice_valid _ _ _ valid headFit
      have inside := caller_region_contains_offset (regionSlice span 0 8) fits i.val i.isLt
      have atHead : (regionSlice span 0 8).Contains address := by
        simpa only [span, writeArea, regionSlice, BitVec.add_zero] using inside
      have atTail : ¬(writeArea m (off + 8#64) rest).Contains address := by
        rw [tail_area]
        exact fun hit => regionSlices_disjoint span 0 8 8 (8 * rest.length) valid (by decide) tailFit _ ⟨atHead, hit⟩
      have held := emitWords_outside m _ rest tail safeTail address atTail
      have byte := read8_of_cell address held
      simpa only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero] using
        byte.trans (emitted_word s src off (safe src List.mem_cons_self) i)
    | succ k =>
      have got := ih m (off + 8#64) tail safeTail k
      have same : m.reg 18#5 = s.reg 18#5 := store_word_keeps _ _ _ _ (by decide)
      have word : m.reg rest[k.val] = s.reg rest[k.val] :=
        store_word_keeps _ _ _ _ (safeTail _ (List.getElem_mem _))
      have delta : 8#64 + BitVec.ofNat 64 (8 * k.val + i.val) = BitVec.ofNat 64 (8 + (8 * k.val + i.val)) :=
        by conv_rhs => rw [BitVec.ofNat_add]
      rw [same, word] at got
      simp only [BitVec.add_assoc, delta] at got
      have offset : 8 * (Fin.succ k).val + i.val = 8 + (8 * k.val + i.val) := by
        simp only [Fin.val_succ]
        omega
      rw [offset]
      simpa only [BitVec.add_assoc] using got

end Crypto.Secp256k1.ECDH.RISCV64
