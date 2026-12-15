import Proofs.Secp256k1PointDouble.RISCVCaller

namespace Crypto.Secp256k1.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta allPerm_true_iff read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Poly1305.RISCV64 (Replay loaded CodeGrants callerEnter fragment_replay execute_grants)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

set_option maxRecDepth 20000
set_option maxHeartbeats 9500000

private theorem keeps_other_image {parent code : List (Array UInt8)} {base addr : Addr}
    {s t : CPU} {ops events} (run : Replay parent base s ops events t)
    (image : loaded code addr s) (rights : CodeGrants code addr s) :
    loaded code addr t ∧ CodeGrants code addr t := by
  induction run with
  | nil => exact ⟨image, rights⟩
  | @step s t op ops events _ grants _ ih =>
    apply ih _ (rights.keep op)
    intro j fit
    have exec := (allPerm_true_iff _ (·.x) _ _).mp rights.executable j fit
    have keep := op.protected_cell s (addr + BitVec.ofNat 64 j) grants
      (by simp only [exec, Bool.not_true, Bool.and_false])
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ keep)).trans (image j fit)

theorem saved_slice (s : CPU) : savedRegion s = regionSlice (reserved s) 320 104 := by
  unfold savedRegion reserved
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem input_source (s : CPU) : source copyIn (openFrame s) = inputBuffer s := by
  unfold source copyIn inputBuffer
  have addr : (openFrame s).reg 10 = s.reg 10#5 := (open_frame_effect s).input
  simp only [addr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem input_destination (s : CPU) : destination copyIn (openFrame s) = regionSlice (reserved s) 32 96 := by
  unfold destination copyIn reserved
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  have addr : (openFrame s).reg 2 = s.reg 2#5 - 400#64 := (open_frame_effect s).stack
  simp only [addr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem opened_readable (s : CPU) (r : Region) (before : Readable s.mem r) :
    Readable (openFrame s).mem r := by
  exact ⟨before.valid, fun p hit => (execute_grants (callerEnter 288 ++ setup) s p 1).2 (before.read p hit)⟩

private theorem input_copy_grant {base : Addr} {s : CPU} (c : Invocation base s) :
    Crypto.Poly1305.RISCV64.DataGrants inputCopies (openFrame s) := by
  rw [← input_copy_shape]
  apply copy_grants
  · intro i bounded
    rw [input_source]
    exact read64_granted _ _ (opened_readable s _ c.input) c.inputAligned (8 * i) (by omega)
      (by change 8 * i + 8 ≤ 96; omega)
  · intro i bounded
    rw [input_destination]
    change (Crypto.RISCV64.Access.write ((reserved s).base + BitVec.ofNat 64 32 +
      BitVec.ofNat 64 (8 * i)) .double).permitted (openFrame s).mem = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have keeps : Writable (openFrame s).mem (reserved s) :=
      ⟨c.stackWrite.valid, fun p hit =>
        (execute_grants (callerEnter 288 ++ setup) s p 1).1.trans (c.stackWrite.write p hit)⟩
    exact write64_granted _ _ keeps c.frame_aligned _ (by omega) (by change _ ≤ 432; omega)

structure PreparedInvocation (base : Addr) (s : CPU) : Prop where
  work : CallerWords base s (loadPoint s)
  inCopy : Copied copyIn (openFrame s) (loadPoint s) 12
  inputPreserved : pointAt (openFrame s) (s.reg 10#5) = pointAt s (s.reg 10#5)
  saveValid : (savedRegion s).Valid
  inputValid : (destination copyIn (openFrame s)).Valid
  inputSeparate : (destination copyIn (openFrame s)).Disjoint (savedRegion s)

theorem prepare_invocation {base : Addr} {s : CPU} (c : Invocation base s) :
    ∃ first second, Replay image base s (callerEnter 288 ++ setup) first (openFrame s) ∧
      Replay image base (openFrame s) inputCopies second (loadPoint s) ∧ PreparedInvocation base s := by
  have copyValid : (destination copyIn (openFrame s)).Valid := by
    rw [input_destination]
    exact regionSlice_valid _ _ _ c.stackWrite.valid (by change _ ≤ 432; decide)
  have copyInside := regionSlice_inside (reserved s) 32 96 c.stackWrite.valid (by change _ ≤ 432; decide)
  have savedValid : (savedRegion s).Valid := by
    rw [saved_slice]
    exact regionSlice_valid _ _ _ c.stackWrite.valid (by change _ ≤ 432; decide)
  have savedInside := regionSlice_inside (reserved s) 320 104 c.stackWrite.valid (by change _ ≤ 432; decide)
  have copyApart : (destination copyIn (openFrame s)).Disjoint (source copyIn (openFrame s)) := by
    rw [input_destination, input_source]
    exact disjoint_subsets c.stackInput copyInside (fun _ h => h)
  have inputValid : (source copyIn (openFrame s)).Valid := by rw [input_source]; exact c.input.valid
  have prepared := load_point_effect s inputValid copyValid copyApart
  obtain ⟨first, second, opened, loadedInput⟩ :=
    load_path c.pc c.parentImage c.parentExec (save_grants c) (input_copy_grant c)
  have frontPath := opened.append loadedInput
  have preservedImage := frontPath.keeps_code c.parentImage c.parentExec
  have observedImage (k : Crypto.P256.PointLoad.ARM64.FieldOp) :=
    keeps_other_image frontPath (c.childImage k) (c.childExec k)
  have permissions (p : Addr) (n : Nat) :
      (loadPoint s).mem.canWrite p n = s.mem.canWrite p n ∧
        (s.mem.canRead p n = true → (loadPoint s).mem.canRead p n = true) := by
    have a := execute_grants (callerEnter 288 ++ setup) s p n
    have b := execute_grants inputCopies (openFrame s) p n
    exact ⟨b.1.trans a.1, fun h => b.2 (a.2 h)⟩
  have tableBefore (p : Addr) (inside : (tableAt base).Contains p) :
      (loadPoint s).mem.cells p = s.mem.cells p := by
    have outsideCopy : ¬(destination copyIn (openFrame s)).Contains p := by
      rw [input_destination]
      exact fun hit => c.stackTable p ⟨copyInside p hit, inside⟩
    have outsideSave : ¬(savedRegion s).Contains p := by
      rw [saved_slice]
      exact fun hit => c.stackTable p ⟨savedInside p hit, inside⟩
    have saved : (openFrame s).mem.cells p = s.mem.cells p := by
      rw [(open_frame_effect s).memory]
      exact writeWords_outside _ _ _ 13 p (caller_outside_delta _ savedValid p outsideSave)
    have copied : (loadPoint s).mem.cells p = (openFrame s).mem.cells p := by
      rw [prepared.memory]
      exact writeWords_outside _ _ _ 12 p (caller_outside_delta _ copyValid p outsideCopy)
    exact copied.trans saved
  have openEffect := open_frame_effect s
  have constants : (loadPoint s).reg 27#5 = (tableAt base).base := by
    exact (prepared.registers 27 (by decide)).trans (openEffect.pool.trans (congrArg (· + 0x968#64) c.pc))
  have coefficient : (loadPoint s).reg 26#5 = (tableAt base).base + 272#64 := by
    refine (prepared.registers 26#5 (by decide)).trans (openEffect.coefficient.trans ?_)
    rw [c.pc]
    change base + 0xa78#64 = base + 0x968#64 + 272#64
    bv_omega
  have primeBytes := Crypto.P256.PointLoad.read_limbs_on c.tableRead.valid tableBefore 0
    (by change 0 + 32 ≤ 304; decide)
  have inverse := Crypto.P256.PointLoad.read_word_on c.tableRead.valid tableBefore 32
    (by change 32 + 8 ≤ 304; decide)
  have b := Crypto.P256.PointLoad.read_limbs_on c.tableRead.valid tableBefore 272
    (by change 272 + 32 ≤ 304; decide)
  have args : CallerWords base s (loadPoint s) := by
    refine ⟨(prepared.registers 2 (by decide)).trans openEffect.stack,
      (prepared.registers 9 (by decide)).trans openEffect.output, constants, coefficient,
      ⟨c.output.valid, fun p h => (permissions p 1).1.trans (c.output.write p h)⟩,
      ⟨c.stackRead.valid, fun p h => (permissions p 1).2 (c.stackRead.read p h)⟩,
      ⟨c.stackWrite.valid, fun p h => (permissions p 1).1.trans (c.stackWrite.write p h)⟩,
      ⟨c.tableRead.valid, fun p h => (permissions p 1).2 (c.tableRead.read p h)⟩, ?_,
      (congrArg BitVec.toNat inverse).trans c.inverseWord, (congrArg Crypto.P256.ModAdd.Words.value b).trans c.coefficientWord,
      preservedImage.1, preservedImage.2, fun k => (observedImage k).1, fun k => (observedImage k).2⟩
    have primeKeep : readLimbs (loadPoint s).mem (tableAt base).base = readLimbs s.mem (tableAt base).base := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using primeBytes
    exact (congrArg Crypto.P256.ModAdd.Words.value primeKeep).trans c.primeWord
  have savedAway : (savedRegion s).Disjoint (inputBuffer s) := by
    rw [saved_slice]
    exact disjoint_subsets c.stackInput savedInside (fun _ h => h)
  have inputStays : pointAt (openFrame s) (s.reg 10#5) = pointAt s (s.reg 10#5) := by
    unfold pointAt
    have limb (off : Nat) (fits : off + 32 ≤ 96) :=
      opened_input_unchanged s _ c.input.valid savedValid savedAway off fits
    have first := limb 0 (by decide)
    have second := limb 32 (by decide)
    have third := limb 64 (by decide)
    change readLimbs (openFrame s).mem (s.reg 10#5 + 0#64) = readLimbs s.mem (s.reg 10#5 + 0#64) at first
    rw [BitVec.add_zero] at first
    change readLimbs (openFrame s).mem (s.reg 10#5 + 32#64) = readLimbs s.mem (s.reg 10#5 + 32#64) at second
    change readLimbs (openFrame s).mem (s.reg 10#5 + 64#64) = readLimbs s.mem (s.reg 10#5 + 64#64) at third
    rw [first, second, third]
  have savesDisjoint : (destination copyIn (openFrame s)).Disjoint (savedRegion s) := by
    rw [input_destination, saved_slice]
    exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stackWrite.valid (by decide) (by change _ ≤ 432; decide)
  exact ⟨first, second, opened, loadedInput, args, prepared, inputStays, savedValid, copyValid, savesDisjoint⟩

end Crypto.Secp256k1.PointDouble.RISCV64
