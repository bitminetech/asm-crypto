import Proofs.AES128CTR.ARM64Linked
import Proofs.AES128CTR.ARM64BitsliceIO
import Proofs.AES128CTR.ARM64Mix
import Proofs.AES128CTR.ARM64ExpandRcon

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation codeLoaded_iff)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (programAt read64_byte)
open Crypto.Poly1305.ARM64 (call_state local_codeLoaded)

def literalAddress (base : BitVec 64) : BitVec 64 := base + BitVec.ofNat 64 literalsOffset

def literalProgram (base : BitVec 64) : Arm64.Program := programAt ⟨literalsOffset, literals⟩ (literalAddress base)

def CtrLiteralsLoaded (base : BitVec 64) (mem : Arm64.Memory) : Prop := (literalProgram base).CodeLoaded mem

theorem CtrNativeRun.keeps_literals {base : BitVec 64} {s out : Arm64.State} {events : List InstructionObservation}
    (run : CtrNativeRun base s events out) (loaded : CtrLiteralsLoaded base s.mem) :
    CtrLiteralsLoaded base out.mem := by
  induction run with
  | nil => exact loaded
  | @step s t op routine events allowed _ _ _ _ ih =>
    apply ih
    change (literalProgram base).CodeLoaded (execute op s).mem
    cases allowed with
    | localStep form => exact local_codeLoaded op form s loaded
    | call displacement => rw [call_state]; exact loaded

private theorem literal_byte (base : BitVec 64) (mem : Arm64.Memory) (loaded : CtrLiteralsLoaded base mem)
    (i : Nat) (within : i < literals.size) :
    mem.read8 (literalAddress base + BitVec.ofNat 64 i) = literals[i].toBitVec ∧
    mem.perm (literalAddress base + BitVec.ofNat 64 i) = some Arm64.Perm.rx ∧
    mem.isLazyFree (literalAddress base + BitVec.ofNat 64 i) = false := by
  have size : (literalProgram base).code.length = literals.size := by simp [literalProgram, programAt]
  have bytes := (codeLoaded_iff.mp loaded).2.2 i (by rwa [size])
  simpa only [literalProgram, programAt, List.getElem_map, Array.getElem_toList] using bytes

private theorem readable_span (mem : Arm64.Memory) (p : BitVec 64) (n : Nat)
    (read : ∀ i < n, mem.perm (p + BitVec.ofNat 64 i) = some Arm64.Perm.rx)
    (stable : ∀ i < n, mem.isLazyFree (p + BitVec.ofNat 64 i) = false) : mem.canRead p n = true := by
  unfold Arm64.Memory.canRead
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have next (i : Nat) : (p + 1#64) + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 1) := by
      rw [Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]
    have tail := ih (p + 1#64)
      (fun i hi => by rw [next]; exact read (i + 1) (by omega))
      (fun i hi => by rw [next]; exact stable (i + 1) (by omega))
    simp only [Bool.and_eq_true] at tail
    obtain ⟨perm, ready⟩ := tail
    have first := read 0 (by omega)
    have second := stable 0 (by omega)
    simp only [BitVec.add_zero] at first second
    simp [Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, first, second, perm, ready, Arm64.Perm.rx]

theorem literal_span_readable (base : BitVec 64) (mem : Arm64.Memory) (loaded : CtrLiteralsLoaded base mem)
    (offset n : Nat) (within : offset + n ≤ literals.size) :
    mem.canRead (literalAddress base + BitVec.ofNat 64 offset) n = true := by
  apply readable_span
  · intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (literal_byte base mem loaded (offset + i) (by omega)).2.1
  · intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (literal_byte base mem loaded (offset + i) (by omega)).2.2

def literalWord (i : Fin 13) : BitVec 64 :=
  if row : i.val < 6 then rowMaskWords.get ⟨i.val, row⟩
  else (#v[0x00aa00aa00aa00aa#64, 0x0000cccc0000cccc#64, 0x00000000f0f0f0f0#64, 0x8040201008040201#64, 0xd503201f0000361b#64, 0x0000000000000000#64, 0x0000000000000001#64]).get
    ⟨i.val - 6, by have := i.isLt; omega⟩

private theorem literal_word_bytes (i : Fin 13) (j : Fin 8) :
    (literalWord i).extractLsb' (8 * j.val) 8 = literals[8 * i.val + j.val]!.toBitVec := by
  revert i j
  decide +kernel

theorem literal_word_loaded (base : BitVec 64) (mem : Arm64.Memory) (loaded : CtrLiteralsLoaded base mem)
    (i : Fin 13) : mem.read64 (literalAddress base + BitVec.ofNat 64 (8 * i.val)) = literalWord i := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit within
  let j : Fin 8 := ⟨bit / 8, by omega⟩
  have bounded : 8 * i.val + j.val < literals.size := by
    have size : literals.size = 104 := by decide +kernel
    have lane := i.isLt
    have byte := j.isLt
    omega
  have octet := read64_byte mem (literalAddress base + BitVec.ofNat 64 (8 * i.val)) j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, (literal_byte base mem loaded _ bounded).1,
    ← getElem!_pos literals _ bounded, ← literal_word_bytes i j] at octet
  have value := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8)) octet
  simp only [BitVec.getLsbD_extractLsb', Nat.mod_lt _ (by decide : 0 < 8), decide_true, Bool.true_and] at value
  have index : 8 * j.val + bit % 8 = bit := by dsimp [j]; omega
  rwa [index] at value

def directionLiteralAddress (base : BitVec 64) (inverse : Bool) : BitVec 64 :=
  literalAddress base + (if inverse then 96#64 else 88#64)

theorem loaded_bitslice_direction (base : BitVec 64) (mem : Arm64.Memory)
    (loaded : CtrLiteralsLoaded base mem) (inverse : Bool) :
    mem.canRead (directionLiteralAddress base inverse) 8 = true ∧
      mem.read64 (directionLiteralAddress base inverse) = (if inverse then 1#64 else 0#64) := by
  cases inverse
  · exact ⟨literal_span_readable base mem loaded 88 8 (by decide +kernel),
      literal_word_loaded base mem loaded 11⟩
  · exact ⟨literal_span_readable base mem loaded 96 8 (by decide +kernel),
      literal_word_loaded base mem loaded 12⟩

theorem loaded_bitslice_reads (base : BitVec 64) (s : Arm64.State) (loaded : CtrLiteralsLoaded base s.mem)
    (pc : s.pc = CtrRoutine.bitslice.address base)
    (data : ∀ i : Fin 8, s.mem.canRead (bitsliceBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (direction : s.mem.canRead (s.readReg64 .x1) 8 = true) : BitsliceReads s := by
  have pool : bitslicePool s = literalAddress base + 48#64 := by
    rw [bitslicePool, pc, CtrRoutine.address, literalAddress, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  refine ⟨data, ?_, direction, ?_, ?_, ?_⟩
  · intro i
    rw [pool, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact literal_span_readable base s.mem loaded _ _ (by have := i.isLt; change 48 + 8 * i.val + 8 ≤ 104; omega)
  · rw [pool]
    exact literal_word_loaded base s.mem loaded 6
  · rw [pool, BitVec.add_assoc]
    exact literal_word_loaded base s.mem loaded 7
  · rw [pool, BitVec.add_assoc]
    exact literal_word_loaded base s.mem loaded 8

theorem loaded_row_masks (base : BitVec 64) (s : Arm64.State) (loaded : CtrLiteralsLoaded base s.mem)
    (pc : s.pc = CtrRoutine.mix.address base + 8#64) : RowMaskAccess s := by
  have pool : rowMaskAddress s = literalAddress base := by
    rw [rowMaskAddress, pc, CtrRoutine.address, literalAddress]
    simp only [BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_⟩
  · intro i
    rw [pool]
    exact literal_span_readable base s.mem loaded _ _ (by have := i.isLt; change 8 * i.val + 8 ≤ 104; omega)
  · intro i
    rw [pool]
    have inside := i.isLt
    have word := literal_word_loaded base s.mem loaded ⟨i.val, by omega⟩
    simpa [literalWord, dif_pos inside] using word

theorem loaded_round_constant (base : BitVec 64) (mem : Arm64.Memory) (loaded : CtrLiteralsLoaded base mem)
    (round : Fin 10) :
    let p := literalAddress base + BitVec.ofNat 64 (72 + round.val)
    mem.canRead p 1 = true ∧ mem.read8 p = (Nat.repeat EthLib.Cryptography.Aes.xtimes round.val 1).toBitVec := by
  have within : 72 + round.val < literals.size := by
    have := round.isLt
    change 72 + round.val < 104
    omega
  have byte := (literal_byte base mem loaded _ within).1
  have spec := (roundConstant_bound round).1
  have value := congrArg UInt8.toBitVec (Option.some.inj ((getElem?_pos literals _ within).symm.trans spec))
  exact ⟨literal_span_readable base mem loaded _ _ (by omega), byte.trans value⟩

end Crypto.AES128CTR.ARM64
