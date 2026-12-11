import Proofs.Ed25519PointEncode.RISCV64FieldAreas

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.ARM64.Imported (write64_cells_outside)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.Ed25519.PublicKey (setSignBit)

def signWordStart := encodeFinishCode.take 4
def signReady (s : CPU) := execute signWordStart s
def signStore : List Op := [scalar (.store .double 6 8 24#64) 4]
def encodeXLimb (s : CPU) := memoryWords s (s.reg 2#5)
def encodeYLimb (s : CPU) := memoryWords s (s.reg 2#5 + 32#64)
def encodedPointStored (s : CPU) := execute encodeFinishCode s

theorem signReady_effect (s : CPU) :
    (signReady s).reg 6#5 = (setSignBit (encodeXLimb s) (encodeYLimb s)).high ∧
      (signReady s).mem = s.mem ∧ (signReady s).reg 8#5 = s.reg 8#5 ∧
      (signReady s).reg 2#5 = s.reg 2#5 ∧ (signReady s).reg 10#5 = s.reg 10#5 := by
  simp (config := {decide := true}) [signReady, signWordStart, encodeFinishCode, execute, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, CPU.advance, CPU.put, CPU.reg, setSignBit,
    encodeXLimb, encodeYLimb, memoryWords, BitVec.add_assoc]

def outputWord (s : CPU) (i : Nat) : Addr :=
  s.mem.read64 (s.reg 2#5 + 32#64 + BitVec.ofNat 64 (8 * i))

def copyWords (s : CPU) (n : Nat) := execute ((List.range n).flatMap encodeOutputWord) s

theorem outputWordEffect (s : CPU) (i : Nat) :
    let out := execute (encodeOutputWord i) s
    out.mem = s.mem.write64 (s.reg 8#5 + BitVec.ofNat 64 (8 * i)) (outputWord s i) ∧
      (∀ r, r ≠ 5#5 → out.reg r = s.reg r) := by
  let got := (s.advance 2).put 5#5 (outputWord s i)
  have addr : s.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i) = s.reg 2#5 + 32#64 + BitVec.ofNat 64 (8 * i) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have load : (scalar (.load .double 5 2 (BitVec.ofNat 64 (32 + 8 * i))) 2).step s = got := by
    change (s.advance 2).put 5#5 (s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i))) = _
    rw [addr]
    rfl
  have store : (scalar (.store .double 5 8 (BitVec.ofNat 64 (8 * i))) 4).step got =
      (got.advance 4).write (s.mem.write64 (s.reg 8#5 + BitVec.ofNat 64 (8 * i)) (outputWord s i)) := by
    change (got.advance 4).write (got.mem.write64 (got.reg 8#5 + BitVec.ofNat 64 (8 * i)) (got.reg 5#5)) = _
    simp (config := {decide := true}) [got]
  simp only [encodeOutputWord, execute, List.foldl_cons, List.foldl_nil, load, store]
  refine ⟨rfl, ?_⟩
  intro r keep
  rw [Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, if_neg keep,
    Crypto.RISCV64.reg_advance]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

def CopySeparation (s : CPU) :=
  ∀ (i : Fin 4) (j : Fin 8),
    32 ≤ (s.reg 2#5 + 32#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - s.reg 8#5).toNat

set_option maxRecDepth 12000 in
theorem copyWordsEffect (s : CPU) (sep : CopySeparation s) (n : Nat) (bound : n ≤ 4) :
    let out := copyWords s n
    out.mem = writeWords s.mem (s.reg 8#5) (outputWord s) n ∧
      ∀ r, r ≠ 5#5 → out.reg r = s.reg r := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ n ih =>
    let mid := copyWords s n
    have before := ih (by omega)
    have after := outputWordEffect mid n
    have original : outputWord mid n = outputWord s n := by
      unfold outputWord
      rw [before.2 2#5 (by decide)]
      apply read64_eq_of_cells
      intro j
      rw [before.1]
      exact writeWords_outside _ _ _ n _ ((show 8 * n ≤ 32 by omega).trans (sep ⟨n, by omega⟩ j))
    have equal : copyWords s (n + 1) = execute (encodeOutputWord n) mid := by
      simp only [copyWords, List.range_succ, List.flatMap_append, List.flatMap_singleton, execute_append]
      rfl
    dsimp only
    rw [equal]
    refine ⟨?_, fun r keep => (after.2 r keep).trans (before.2 r keep)⟩
    rw [after.1, before.1, before.2 8#5 (by decide), original]
    rfl

private theorem finishShape (s : CPU) :
    encodedPointStored s = execute signStore (copyWords (signReady s) 4) := by
  unfold encodedPointStored signReady copyWords
  rw [show encodeFinishCode = signWordStart ++ (List.range 4).flatMap encodeOutputWord ++ signStore from rfl,
    execute_append, execute_append]

attribute [local irreducible] signReady encodedPointStored copyWords

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem finishMemory (s : CPU) (sep : CopySeparation s) :
    let p := s.reg 8#5
    (encodedPointStored s).mem =
      (writeWords s.mem p (outputWord s) 4).write64 (p + 24#64)
        (setSignBit (encodeXLimb s) (encodeYLimb s)).high := by
  have signs := signReady_effect s
  have ready : CopySeparation (signReady s) := by
    intro i j
    rw [signs.2.2.1, signs.2.2.2.1]
    exact sep i j
  have copy := copyWordsEffect (signReady s) ready 4 (by decide)
  have words : outputWord (signReady s) = outputWord s := funext fun _ => by
    simp only [outputWord, signs.2.1, signs.2.2.2.1]
  rw [finishShape]
  let y := copyWords (signReady s) 4
  change y.mem.write64 (y.reg 8#5 + 24#64) (y.reg 6#5) = _
  rw [copy.1, copy.2 8#5 (by decide), copy.2 6#5 (by decide), signs.1, signs.2.1, signs.2.2.1, words]

theorem finishRegisters (s : CPU) (sep : CopySeparation s) :
    let out := encodedPointStored s
    out.reg 8#5 = s.reg 8#5 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = s.reg 10#5 := by
  have sign := signReady_effect s
  have ready : CopySeparation (signReady s) := by
    intro i j
    rw [sign.2.2.1, sign.2.2.2.1]
    exact sep i j
  have copy := (copyWordsEffect (signReady s) ready 4 (by decide)).2
  let mid := copyWords (signReady s) 4
  rw [finishShape]
  have preserved (r : BitVec 5) : (execute signStore mid).reg r = mid.reg r := by
    change ((mid.advance 4).write _).reg r = mid.reg r
    rw [Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_advance]
  exact ⟨(preserved _).trans ((copy _ (by decide)).trans sign.2.2.1),
    (preserved _).trans ((copy _ (by decide)).trans sign.2.2.2.1),
    (preserved _).trans ((copy _ (by decide)).trans sign.2.2.2.2)⟩

end Crypto.Ed25519.PointEncode.RISCV64
