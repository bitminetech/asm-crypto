import Proofs.Secp256k1PointAdd.RISCVCaller

namespace Crypto.Secp256k1.PointAdd.RISCV64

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

theorem saved_slice (s : CPU) : savedRegion s = regionSlice (reserved s) 480 104 := by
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
  have addr : (openFrame s).reg 2 = s.reg 2#5 - 560#64 := (open_frame_effect s).stack
  simp only [addr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem opened_readable (s : CPU) (r : Region) (before : Readable s.mem r) :
    Readable (openFrame s).mem r := by
  exact ⟨before.valid, fun p hit => (execute_grants (enterCode ++ setup) s p 1).2 (before.read p hit)⟩

theorem second_source (s : CPU) : source copySecond (openFrame s) = secondBuffer s := by
  unfold source copySecond secondBuffer
  have addr : (openFrame s).reg 11 = s.reg 11#5 := (open_frame_effect s).second
  simp only [addr, BitVec.add_zero]

theorem second_destination (s : CPU) :
    destination copySecond (openFrame s) = regionSlice (reserved s) 128 96 := by
  unfold destination copySecond reserved
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  have addr : (openFrame s).reg 2 = s.reg 2#5 - 560#64 := (open_frame_effect s).stack
  rw [addr]
  congr 1
  bv_omega

private theorem input_geometry {base : Addr} {s : CPU} (c : Invocation base s) : InputGeometry s := by
  constructor
  · rw [input_source]; exact c.input.valid
  · rw [input_destination]; exact regionSlice_valid _ _ _ c.stackWrite.valid (by change _ ≤ 592; decide)
  · rw [input_destination, input_source]
    exact disjoint_subsets c.stackInput
      (regionSlice_inside _ _ _ c.stackWrite.valid (by change _ ≤ 592; decide)) (fun _ h => h)
  · rw [second_source]; exact c.second.valid
  · rw [second_destination]; exact regionSlice_valid _ _ _ c.stackWrite.valid (by change _ ≤ 592; decide)
  · rw [second_destination, second_source]
    exact disjoint_subsets c.stackSecond
      (regionSlice_inside _ _ _ c.stackWrite.valid (by change _ ≤ 592; decide)) (fun _ h => h)

private theorem input_copy_grant {base : Addr} {s : CPU} (c : Invocation base s)
    (copied : InputsCopied s) : Crypto.Poly1305.RISCV64.DataGrants inputCopies (openFrame s) := by
  rw [inputCopies, Crypto.Poly1305.RISCV64.dataGrants_append]
  change _ ∧ Crypto.Poly1305.RISCV64.DataGrants secondCopies (loadFirst s)
  have writable : Writable (openFrame s).mem (reserved s) :=
    ⟨c.stackWrite.valid, fun p hit =>
      (execute_grants (enterCode ++ setup) s p 1).1.trans (c.stackWrite.write p hit)⟩
  constructor
  · rw [← input_copy_shape]
    apply copy_grants
    · intro i bounded
      rw [input_source]
      exact read64_granted _ _ (opened_readable s _ c.input) c.inputAligned (8 * i) (by omega)
        (by change _ ≤ 96; omega)
    · intro i bounded
      rw [input_destination]
      change (Crypto.RISCV64.Access.write ((reserved s).base + BitVec.ofNat 64 32 +
        BitVec.ofNat 64 (8 * i)) .double).permitted (openFrame s).mem = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact write64_granted _ _ writable c.frame_aligned _ (by omega) (by change _ ≤ 592; omega)
  · rw [← second_copy_shape]
    apply copy_grants
    · intro i bounded
      rw [copied.secondSource, second_source]
      have canRead := opened_readable s _ c.second
      have fresh : Readable (loadFirst s).mem (secondBuffer s) :=
        ⟨canRead.valid, fun p hit => (execute_grants firstCopies (openFrame s) p 1).2 (canRead.read p hit)⟩
      exact read64_granted _ _ fresh c.secondAligned (8 * i) (by omega) (by change _ ≤ 96; omega)
    · intro i bounded
      rw [copied.secondDestination, second_destination]
      change (Crypto.RISCV64.Access.write ((reserved s).base + BitVec.ofNat 64 128 +
        BitVec.ofNat 64 (8 * i)) .double).permitted (loadFirst s).mem = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have fresh : Writable (loadFirst s).mem (reserved s) :=
        ⟨writable.valid, fun p hit =>
          (execute_grants firstCopies (openFrame s) p 1).1.trans (writable.write p hit)⟩
      exact write64_granted _ _ fresh c.frame_aligned _ (by omega) (by change _ ≤ 592; omega)

structure PreparedInvocation (base : Addr) (s : CPU) : Prop where
  work : CallerWords base s (loadPoint s)
  inCopy : InputsCopied s
  geometry : InputGeometry s
  inputPreserved : pointAt (openFrame s) (s.reg 10#5) = pointAt s (s.reg 10#5)
  secondPreserved : pointAt (openFrame s) (s.reg 11#5) = pointAt s (s.reg 11#5)
  saveValid : (savedRegion s).Valid
  inputSeparate : (destination copyIn (openFrame s)).Disjoint (savedRegion s)
  secondSeparate : (destination copySecond (openFrame s)).Disjoint (savedRegion s)

theorem prepare_invocation {base : Addr} {s : CPU} (c : Invocation base s) :
    ∃ first second, Replay image base s (enterCode ++ setup) first (openFrame s) ∧
      Replay image base (openFrame s) inputCopies second (loadPoint s) ∧ PreparedInvocation base s := by
  have geometry := input_geometry c
  have copyInside := regionSlice_inside (reserved s) 32 96 c.stackWrite.valid (by change _ ≤ 592; decide)
  have secondInside := regionSlice_inside (reserved s) 128 96 c.stackWrite.valid (by change _ ≤ 592; decide)
  have savedValid : (savedRegion s).Valid := by
    rw [saved_slice]
    exact regionSlice_valid _ _ _ c.stackWrite.valid (by change _ ≤ 592; decide)
  have savedInside := regionSlice_inside (reserved s) 480 104 c.stackWrite.valid (by change _ ≤ 592; decide)
  have prepared := load_point_effect s geometry
  obtain ⟨first, second, opened, loadedInput⟩ :=
    load_path c.pc c.parentImage c.parentExec (save_grants c) (input_copy_grant c prepared)
  have frontPath := opened.append loadedInput
  have preservedImage := frontPath.keeps_code c.parentImage c.parentExec
  have observedImage (k : Crypto.P256.PointLoad.ARM64.FieldOp) :=
    keeps_other_image frontPath (c.childImage k) (c.childExec k)
  have permissions (p : Addr) (n : Nat) :
      (loadPoint s).mem.canWrite p n = s.mem.canWrite p n ∧
        (s.mem.canRead p n = true → (loadPoint s).mem.canRead p n = true) := by
    have a := execute_grants (enterCode ++ setup) s p n
    have b := execute_grants inputCopies (openFrame s) p n
    exact ⟨b.1.trans a.1, fun h => b.2 (a.2 h)⟩
  have tableBefore (p : Addr) (inside : (tableAt base).Contains p) :
      (loadPoint s).mem.cells p = s.mem.cells p := by
    have outsideCopy : ¬(destination copyIn (openFrame s)).Contains p := by
      rw [input_destination]
      exact fun hit => c.stackTable p ⟨copyInside p hit, inside⟩
    have outsideSecond : ¬(destination copySecond (openFrame s)).Contains p := by
      rw [second_destination]
      exact fun hit => c.stackTable p ⟨secondInside p hit, inside⟩
    have outsideSave : ¬(savedRegion s).Contains p := by
      rw [saved_slice]
      exact fun hit => c.stackTable p ⟨savedInside p hit, inside⟩
    have saved : (openFrame s).mem.cells p = s.mem.cells p := by
      rw [(open_frame_effect s).memory]
      exact writeWords_outside _ _ _ 13 p (caller_outside_delta _ savedValid p outsideSave)
    have copied : (loadPoint s).mem.cells p = (openFrame s).mem.cells p := by
      exact prepared.outside geometry outsideCopy outsideSecond
    exact copied.trans saved
  have openEffect := open_frame_effect s
  have constants : (loadPoint s).reg 27#5 = (tableAt base).base := by
    exact (prepared.registers 27 (by decide)).trans (openEffect.pool.trans (congrArg (· + 0xc38#64) c.pc))
  have coefficient : (loadPoint s).reg 26#5 = (tableAt base).base + 272#64 := by
    refine (prepared.registers 26#5 (by decide)).trans (openEffect.coefficient.trans ?_)
    rw [c.pc]
    change base + 0xd48#64 = base + 0xc38#64 + 272#64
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
  have stays (r : Region) (bytes : r.bytes = 96) (valid : r.Valid) (sep : (reserved s).Disjoint r) :
      pointAt (openFrame s) r.base = pointAt s r.base := by
    have savedAway : (savedRegion s).Disjoint r := by
      rw [saved_slice]
      exact disjoint_subsets sep savedInside (fun _ h => h)
    unfold pointAt
    have limb (off : Nat) (fits : off + 32 ≤ 96) :
        readLimbs (openFrame s).mem (r.base + BitVec.ofNat 64 off) =
          readLimbs s.mem (r.base + BitVec.ofNat 64 off) :=
      opened_input_unchanged s r valid savedValid savedAway off (by rw [bytes]; exact fits)
    have x := limb 0 (by decide)
    have y := limb 32 (by decide)
    have z := limb 64 (by decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at x
    rw [x, y, z]
  have savesDisjoint : (destination copyIn (openFrame s)).Disjoint (savedRegion s) := by
    rw [input_destination, saved_slice]
    exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stackWrite.valid (by decide) (by change _ ≤ 592; decide)
  have secondDisjoint : (destination copySecond (openFrame s)).Disjoint (savedRegion s) := by
    rw [second_destination, saved_slice]
    exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stackWrite.valid (by decide) (by change _ ≤ 592; decide)
  have firstRead : pointAt (openFrame s) (s.reg 10#5) = pointAt s (s.reg 10#5) :=
    stays (inputBuffer s) rfl c.input.valid c.stackInput
  have secondRead : pointAt (openFrame s) (s.reg 11#5) = pointAt s (s.reg 11#5) :=
    stays (secondBuffer s) rfl c.second.valid c.stackSecond
  have ready : PreparedInvocation base s :=
    ⟨args, prepared, geometry, firstRead, secondRead, savedValid, savesDisjoint, secondDisjoint⟩
  exact ⟨first, second, opened, loadedInput, ready⟩

end Crypto.Secp256k1.PointAdd.RISCV64
