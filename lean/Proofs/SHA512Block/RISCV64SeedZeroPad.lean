import Proofs.SHA512Block.RISCV64BlockBoundaries

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute execute_append decodeChunk)
open Crypto.ARM64.Imported (read8_write8 cells_write8_outside byte128_address_inj address_delta)

def seedPadGuard : Op := scalar (.branch .geu 5 28 16#64) 4
def seedPadBody : List Op :=
  [scalar (.add 6 18 5) 4, scalar (.store .byte 0 6 0#64) 4,
    scalar (.addi 5 5 1#64) 2, scalar (.jump (-14#64)) 2]

def seedPadCycle := seedPadGuard :: seedPadBody
def seedPadGuardImage := (Crypto.SHA512SeedImage.RISCV64.final.drop 24).take 1
def seedPadBodyImage := (Crypto.SHA512SeedImage.RISCV64.final.drop 25).take 4

theorem seedPad_decodes :
    seedPadGuardImage.mapM decodeChunk = some [seedPadGuard] ∧
      seedPadBodyImage.mapM decodeChunk = some seedPadBody := by decide +kernel

private theorem seedPadGuard_more (s : CPU) (index : s.reg 5#5 < s.reg 28#5) :
    seedPadGuard.step s = s.advance 4 := by
  have notTaken : Branch.taken .geu (s.reg 5#5) (s.reg 28#5) = false := by
    unfold Branch.taken
    simp [BitVec.ult_eq_decide, BitVec.lt_def.mp index]
  simp [seedPadGuard, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, notTaken]

def afterZeroByte (s : CPU) : CPU :=
  let address := s.reg 18#5 + s.reg 5#5
  ((s.put 6#5 address).write (s.mem.write8 address 0#8)).put 5#5 (s.reg 5#5 + 1#64)

set_option maxHeartbeats 2000000 in
theorem seedPadCycle_effect (s : CPU) (more : s.reg 5#5 < s.reg 28#5) :
    execute seedPadCycle s = afterZeroByte s := by
  rw [show seedPadCycle = [seedPadGuard] ++ seedPadBody by rfl, execute_append,
    show execute [seedPadGuard] s = seedPadGuard.step s by rfl, seedPadGuard_more s more]
  let address := s.reg 18#5 + s.reg 5#5
  let afterAddress := (s.advance 8).put 6#5 address
  let afterStore := (afterAddress.advance 4).write (s.mem.write8 address 0#8)
  let afterIndex := (afterStore.advance 2).put 5#5 (s.reg 5#5 + 1#64)
  have addressStep : (scalar (.add 6 18 5) 4).step (s.advance 4) = afterAddress := by
    change ((s.advance 4).advance 4).put 6#5 address = afterAddress
    simp [afterAddress, CPU.advance, BitVec.add_assoc]
  have storeStep : (scalar (.store .byte 0 6 0#64) 4).step afterAddress = afterStore := by
    change (afterAddress.advance 4).write (afterAddress.mem.write8
      (afterAddress.reg 6#5 + 0#64) ((afterAddress.reg 0#5).setWidth 8)) = _
    simp [afterAddress, afterStore]
  have indexStep : (scalar (.addi 5 5 1#64) 2).step afterStore = afterIndex := by
    change (afterStore.advance 2).put 5#5 (afterStore.reg 5#5 + 1#64) = _
    simp (config := {decide := true}) [afterStore, afterIndex, afterAddress]
  simp only [seedPadBody, execute, List.foldl_cons, List.foldl_nil, addressStep, storeStep, indexStep]
  have rip : afterIndex.pc + (-14#64) = s.pc := by
    simp only [afterIndex, afterStore, afterAddress, Crypto.RISCV64.pc_put,
      Crypto.RISCV64.pc_write, Crypto.RISCV64.pc_advance, BitVec.add_assoc]
    simp
  change {afterIndex with pc := afterIndex.pc + (-14#64)} = afterZeroByte s
  rw [rip]
  rfl

def runSeedZeroPad (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => execute seedPadCycle (runSeedZeroPad s n)

structure SeedZeroPadPrefix (s out : CPU) (n : Nat) : Prop where
  pc : out.pc = s.pc
  index : out.reg 5#5 = BitVec.ofNat 64 (33 + n)
  buffer : out.reg 18#5 = s.reg 18#5
  limit : out.reg 28#5 = s.reg 28#5
  context : out.reg 8#5 = s.reg 8#5
  output : out.reg 9#5 = s.reg 9#5
  stack : out.reg 2#5 = s.reg 2#5
  zeroed : ∀ i, 33 ≤ i → i < 33 + n → out.mem.read8 (s.reg 18#5 + BitVec.ofNat 64 i) = 0#8
  outside : ∀ p, (p - s.reg 18#5).toNat < 33 ∨ 33 + n ≤ (p - s.reg 18#5).toNat →
    out.mem.cells p = s.mem.cells p

private theorem afterZeroByte_pointers (s : CPU) :
    (afterZeroByte s).reg 5#5 = s.reg 5#5 + 1#64 ∧
      (afterZeroByte s).reg 18#5 = s.reg 18#5 ∧
      (afterZeroByte s).reg 28#5 = s.reg 28#5 := by
  simp (config := {decide := true}) [afterZeroByte]

private theorem afterZeroByte_frame (s : CPU) :
    (afterZeroByte s).reg 8#5 = s.reg 8#5 ∧
      (afterZeroByte s).reg 9#5 = s.reg 9#5 ∧ (afterZeroByte s).reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [afterZeroByte]

theorem runSeedZeroPad_result (s : CPU) (first : s.reg 5#5 = 33#64) (stop : s.reg 28#5 = 128#64)
    (n : Nat) (bound : n ≤ 95) : SeedZeroPadPrefix s (runSeedZeroPad s n) n := by
  induction n with
  | zero => exact ⟨rfl, first, rfl, rfl, rfl, rfl, rfl, fun _ a b => False.elim (by omega), fun _ _ => rfl⟩
  | succ n ih =>
    let mid := runSeedZeroPad s n
    have kept := ih (by omega)
    have stillPadding : mid.reg 5#5 < mid.reg 28#5 := by
      rw [show mid.reg 5#5 = _ from kept.index, show mid.reg 28#5 = _ from kept.limit, stop,
        BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 33 + n < 2 ^ 64)]
      change 33 + n < 128
      omega
    change SeedZeroPadPrefix s (execute seedPadCycle mid) (n + 1)
    rw [seedPadCycle_effect mid stillPadding]
    have ptr := afterZeroByte_pointers mid
    have store : (afterZeroByte mid).mem = mid.mem.write8 (s.reg 18#5 + BitVec.ofNat 64 (33 + n)) 0#8 := by
      change mid.mem.write8 (mid.reg 18#5 + mid.reg 5#5) 0#8 = _
      rw [show mid.reg 5#5 = _ from kept.index, show mid.reg 18#5 = _ from kept.buffer]
    have frame := afterZeroByte_frame mid
    refine ⟨kept.pc, ?_, ptr.2.1.trans kept.buffer, ptr.2.2.trans kept.limit,
      frame.1.trans kept.context, frame.2.1.trans kept.output, frame.2.2.trans kept.stack, ?_, ?_⟩
    · rw [ptr.1, show mid.reg 5#5 = _ from kept.index, ← BitVec.ofNat_add (33 + n) 1, Nat.add_assoc]
    · intro i low hi
      rw [store, read8_write8]
      by_cases same : i = 33 + n
      · subst i
        rw [if_pos rfl]
      · have distinct : s.reg 18#5 + BitVec.ofNat 64 i ≠ s.reg 18#5 + BitVec.ofNat 64 (33 + n) := by
          exact fun equal => same ((byte128_address_inj (s.reg 18#5) ⟨i, by omega⟩ ⟨33 + n, by omega⟩).mp equal)
        rw [if_neg distinct]
        exact kept.zeroed _ low (by omega)
    · intro p outside
      rw [store]
      have distinct : p ≠ s.reg 18#5 + BitVec.ofNat 64 (33 + n) := by
        intro equal
        rw [equal, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 33 + n < 2 ^ 64)] at outside
        omega
      exact (cells_write8_outside _ _ _ _ distinct).trans (kept.outside p (by omega))

end Crypto.SHA512Block.RISCV64
