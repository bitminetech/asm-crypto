import Proofs.ARM64.SHARounds

namespace Crypto.ARM64.SHA

open Crypto.Reference.WordModel
open EthLib.Cryptography.Hash.Sha256
open Crypto.ARM64.Imported (runWords runWords_append)

def constantGroup (group : Nat) : BitVec 128 :=
  pack4 (EthLib.Cryptography.Hash.Sha256.K[4 * group]!).toBitVec (EthLib.Cryptography.Hash.Sha256.K[4 * group + 1]!).toBitVec
    (EthLib.Cryptography.Hash.Sha256.K[4 * group + 2]!).toBitVec (EthLib.Cryptography.Hash.Sha256.K[4 * group + 3]!).toBitVec

private theorem scheduleReg_period (g : Nat) : scheduleReg (g + 4) = scheduleReg g := by
  simp only [scheduleReg, Nat.add_mod_right]

private theorem scheduleReg_different (g j : Nat) (lo : g < j) (hi : j < g + 4) :
    scheduleReg j ≠ scheduleReg g := by
  intro equal
  have values := congrArg BitVec.toNat equal
  simp only [scheduleReg, BitVec.toNat_ofNat] at values
  omega

def roundsCode : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 =>
      if inside : n < 16 then roundsCode n ++ roundGroupCode ⟨n, inside⟩ else []

/-- The executable round groups occur contiguously, after the block load and
before the two feed-forward instructions. -/
theorem rounds_code_in_image :
    (imageWords.toList.drop (0xb4 / 4)).take (12 * 7 + 4 * 5) = roundsCode 16 := by
  decide +kernel

structure RoundsInvariant (s out : Arm64.State) (input : Block) (initial : Spec.State)
    (group : Nat) : Prop where
  memory : out.mem = s.mem
  status : out.status = s.status
  keyCursor : out.readReg64 .x10 = s.readReg64 .x10 + BitVec.ofNat 64 (16 * group)
  schedule : ∀ j, group ≤ j → j < group + 4 → j < 16 →
    out.readVReg128 (scheduleReg j) = scheduleGroup input (4 * j)
  saved : ∀ r : BitVec 5, r = 2 ∨ r = 3 → out.readVReg128 r = s.readVReg128 r
  working : (out.readVReg128 0, out.readVReg128 1) =
    pack (Spec.rounds input initial (4 * group)).words

theorem rounds_prefix (s : Arm64.State) (input : Block) (initial : Spec.State)
    (start : RoundsInvariant s s input initial 0)
    (keysReadable : ∀ j < 16,
      s.mem.canRead (s.readReg64 .x10 + BitVec.ofNat 64 (16 * j)) 16 = true)
    (keysCorrect : ∀ j < 16,
      s.mem.readSimdSized .Q128 (s.readReg64 .x10 + BitVec.ofNat 64 (16 * j)) = constantGroup j)
    (group : Nat) (bound : group ≤ 16) :
    ∃ out, runWords (roundsCode group) s = some out ∧ RoundsInvariant s out input initial group := by
  induction group with
  | zero => exact ⟨s, rfl, start⟩
  | succ g ih =>
    have inside : g < 16 := by omega
    obtain ⟨mid, ran, invariant⟩ := ih (by omega)
    let current := (Spec.rounds input initial (4 * g)).words
    let k0 := (EthLib.Cryptography.Hash.Sha256.K[4 * g]!).toBitVec
    let k1 := (EthLib.Cryptography.Hash.Sha256.K[4 * g + 1]!).toBitVec
    let k2 := (EthLib.Cryptography.Hash.Sha256.K[4 * g + 2]!).toBitVec
    let k3 := (EthLib.Cryptography.Hash.Sha256.K[4 * g + 3]!).toBitVec
    let slot : Fin 16 := ⟨g, inside⟩
    let out := groupOutput slot mid input current k0 k1 k2 k3
    have readKey : mid.mem.canRead (mid.readReg64 .x10) 16 = true := by
      rw [invariant.memory, invariant.keyCursor]
      exact keysReadable g inside
    have key : mid.mem.readSimdSized .Q128 (mid.readReg64 .x10) = pack4 k0 k1 k2 k3 := by
      rw [invariant.memory, invariant.keyCursor]
      exact keysCorrect g inside
    have w0 := invariant.schedule g (by omega) (by omega) inside
    have w1 (early : g < 12) := invariant.schedule (g + 1) (by omega) (by omega) (by omega)
    have w2 (early : g < 12) := invariant.schedule (g + 2) (by omega) (by omega) (by omega)
    have w3 (early : g < 12) := invariant.schedule (g + 3) (by omega) (by omega) (by omega)
    have finished := round_group_execute slot mid input current k0 k1 k2 k3 readKey key w0
      (fun early => by simpa only [Nat.mul_add, Nat.mul_one] using w1 early)
      (fun early => by simpa only [Nat.mul_add, Nat.reduceMul] using w2 early)
      (fun early => by simpa only [Nat.mul_add, Nat.reduceMul] using w3 early)
      (congrArg Prod.fst invariant.working) (congrArg Prod.snd invariant.working)
    refine ⟨out, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [roundsCode, dif_pos inside, runWords_append, ran, Option.bind_some]
      exact finished
    · exact (group_output_mem _ _ _ _ _ _ _ _).trans invariant.memory
    · exact (group_output_status _ _ _ _ _ _ _ _).trans invariant.status
    · rw [show out.readReg64 .x10 = mid.readReg64 .x10 + 16 from group_output_key _ _ _ _ _ _ _ _,
        invariant.keyCursor, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    · intro j low high active
      rw [show out.readVReg128 (scheduleReg j) = _ from group_output_schedule _ _ _ _ _ _ _ _ j]
      change (if g < 12 && scheduleReg j == scheduleReg g then scheduleGroup input (4 * g + 16)
        else mid.readVReg128 (scheduleReg j)) = _
      by_cases last : j = g + 4
      · subst j
        have early : g < 12 := by omega
        simp only [early, scheduleReg_period, beq_self_eq_true, decide_true, Bool.and_self, if_true,
          Nat.mul_add, Nat.reduceMul]
      · have different : scheduleReg j ≠ scheduleReg g := scheduleReg_different g j (by omega) (by omega)
        have noBit : (scheduleReg j == scheduleReg g) = false := by simpa using different
        simp only [noBit, Bool.and_false, Bool.false_eq_true, if_false]
        exact invariant.schedule j (by omega) (by omega) active
    · intro r hs
      exact (group_output_saved slot mid input current k0 k1 k2 k3 r hs).trans (invariant.saved r hs)
    · have working := group_output_working slot mid input current k0 k1 k2 k3
      change (_, _) = _ at working
      rw [working]
      have g1 : 4 * (g + 1) = ((4 * g + 1) + 1 + 1 + 1) := by omega
      rw [g1]
      simp only [Spec.rounds]
      rfl

def feedForwardWords : List (BitVec 32) := [0x4ea28400, 0x4ea38421]

theorem feed_forward_code_in_image :
    (imageWords.toList.drop (0x254 / 4)).take 2 = feedForwardWords := by
  decide +kernel

private theorem feed_forward_decode : feedForwardWords.mapM Arm64.decode = some
    [.simdThreeSame true false 2 2 16 0 0, .simdThreeSame true false 2 3 16 1 1] := by
  decide +kernel

private def finish (s : Arm64.State) (left right : BitVec 128) : Arm64.State :=
  ((s.writeVReg128 0 left).advancePC.writeVReg128 1 right).advancePC

theorem feed_forward (s : Arm64.State) (input : Block) (initial : Spec.State)
    (work : (s.readVReg128 0, s.readVReg128 1) = pack (Spec.rounds input initial 64).words)
    (save : (s.readVReg128 2, s.readVReg128 3) = pack initial.words) :
    ∃ out, runWords feedForwardWords s = some out ∧ out.mem = s.mem ∧ out.status = s.status ∧
      (out.readVReg128 0, out.readVReg128 1) = pack (Spec.compression input initial).words := by
  let first := (pack (Spec.compression input initial).words).1
  let second := (pack (Spec.compression input initial).words).2
  refine ⟨finish s first second, ?_, rfl, rfl, rfl⟩
  rw [Crypto.ARM64.Imported.runWords_decode, feed_forward_decode]
  change some (Arm64.execInstWithSvc Arm64.noSyscalls (.simdThreeSame true false 2 3 16 1 1)
    (Arm64.execInstWithSvc Arm64.noSyscalls (.simdThreeSame true false 2 2 16 0 0) s)) = _
  rw [step_add, step_add]
  have secondWork (v : BitVec 128) : ((s.writeVReg128 0 v).advancePC).readVReg128 1 = s.readVReg128 1 := rfl
  have secondSave (v : BitVec 128) : ((s.writeVReg128 0 v).advancePC).readVReg128 3 = s.readVReg128 3 := rfl
  rw [secondWork, secondSave]
  have w0 := congrArg Prod.fst work
  have w1 := congrArg Prod.snd work
  have s0 := congrArg Prod.fst save
  have s1 := congrArg Prod.snd save
  change s.readVReg128 0 = _ at w0
  change s.readVReg128 1 = _ at w1
  change s.readVReg128 2 = _ at s0
  change s.readVReg128 3 = _ at s1
  rw [w0, w1, s0, s1]
  simp only [pack, Spec.State.words, packedAdd_eq]
  rfl

def blockLoadWords : List (BitVec 32) :=
  [0x4c402044, 0x6e200884, 0x6e2008a5, 0x6e2008c6, 0x6e2008e7, 0x4ea01c02, 0x4ea11c23, 0xaa0403ea]

theorem block_load_code_in_image :
    (imageWords.toList.drop (0x94 / 4)).take 8 = blockLoadWords := by
  decide +kernel

private theorem block_load_decode : blockLoadWords.mapM Arm64.decode = some
    [.simdLdSt1Multi true true 0 4 .x2 false 0 4,
      .simdTwoRegMisc true true 0 0 4 4, .simdTwoRegMisc true true 0 0 5 5,
      .simdTwoRegMisc true true 0 0 6 6, .simdTwoRegMisc true true 0 0 7 7,
      .simdThreeSame true false 2 0 3 0 2, .simdThreeSame true false 2 1 3 1 3,
      .logicalShift .W64 .ORR .x10 .xzr .x4 .LSL 0] := by
  decide +kernel

def swap32 (w : BitVec 32) : BitVec 32 :=
  w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8

def swapBlockLanes (v : BitVec 128) : BitVec 128 :=
  pack4 (swap32 (v.extractLsb' 0 32)) (swap32 (v.extractLsb' 32 32))
    (swap32 (v.extractLsb' 64 32)) (swap32 (v.extractLsb' 96 32))

private def evalRevWord (w : BitVec 32) : BitVec 32 := Id.run do
  let mut acc : BitVec 32 := 0
  for i in [0:4] do
    let elem := (w >>> (i * 8)) &&& 255
    acc := acc ||| (elem <<< ((4 - 1 - i) * 8))
  return acc

private theorem evalRevWord_eq (w : BitVec 32) : evalRevWord w = swap32 w := by
  simp only [evalRevWord, swap32, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, pure_bind, List.forIn_pure_yield_eq_foldl, bind_pure, Id.run_pure]
  change (List.range' 0 4 1).foldl _ 0 = _
  simp only [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat' rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (config := { decide := true })

theorem step_rev32 (s : Arm64.State) (r : BitVec 5) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.simdTwoRegMisc true true 0 0 r r) s =
      (s.writeVReg128 r (swapBlockLanes (s.readVReg128 r))).advancePC := by
  change (s.writeVReg128 r (pack4 (evalRevWord ((s.readVReg128 r).extractLsb' 0 32))
    (evalRevWord ((s.readVReg128 r).extractLsb' 32 32))
    (evalRevWord ((s.readVReg128 r).extractLsb' 64 32))
    (evalRevWord ((s.readVReg128 r).extractLsb' 96 32)))).advancePC = _
  simp only [evalRevWord_eq, swapBlockLanes]

theorem step_mov_vec (s : Arm64.State) (d n : BitVec 5) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.simdThreeSame true false 2 n 3 n d) s =
      (s.writeVReg128 d (s.readVReg128 n)).advancePC := by
  change (s.writeVReg128 d (s.readVReg128 n ||| s.readVReg128 n)).advancePC = _
  rw [BitVec.or_self]

theorem step_mov_key (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.logicalShift .W64 .ORR .x10 .xzr .x4 .LSL 0) s =
      (s.writeReg64 .x10 (s.readReg64 .x4)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical]

theorem step_block_load (s : Arm64.State)
    (readable : s.mem.canRead (s.readReg64 .x2) 64 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.simdLdSt1Multi true true 0 4 .x2 false 0 4) s =
      (Arm64.simdLoadRegs .Q128 s.mem 4 4 (s.readReg64 .x2) s).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.checkRegSPAligned, Arm64.SimdMemSize.ofQ,
    Arm64.SimdMemSize.bytes, readable]

private def revAt (s : Arm64.State) (r : BitVec 5) : Arm64.State :=
  (s.writeVReg128 r (swapBlockLanes (s.readVReg128 r))).advancePC

private def loaded (s : Arm64.State) : Arm64.State :=
  (Arm64.simdLoadRegs .Q128 s.mem 4 4 (s.readReg64 .x2) s).advancePC

private def rewired (s : Arm64.State) : Arm64.State :=
  let saved := (s.writeVReg128 2 (s.readVReg128 0)).advancePC
  (saved.writeVReg128 3 (saved.readVReg128 1)).advancePC

private def prepare (s : Arm64.State) : Arm64.State :=
  let v := rewired (revAt (revAt (revAt (revAt (loaded s) 4) 5) 6) 7)
  (v.writeReg64 .x10 (v.readReg64 .x4)).advancePC

private theorem execute_prepare (s : Arm64.State)
    (readable : s.mem.canRead (s.readReg64 .x2) 64 = true) :
    runWords blockLoadWords s = some (prepare s) := by
  rw [Crypto.ARM64.Imported.runWords_decode, block_load_decode]
  simp only [Option.map_some, Crypto.ARM64.Imported.runDecoded, step_block_load _ readable, step_rev32,
    step_mov_vec, step_mov_key]
  unfold prepare rewired revAt loaded
  rfl

private theorem vwrite_mem (s : Arm64.State) (r : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 r v).mem = s.mem := rfl
private theorem vwrite_gpr (s : Arm64.State) (r : BitVec 5) (v : BitVec 128) (x : Arm64.Reg) :
    (s.writeVReg128 r v).readReg64 x = s.readReg64 x := rfl
private theorem vwrite_read (s : Arm64.State) (i j : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 i v).readVReg128 j = if j = i then v else s.readVReg128 j := rfl
private theorem advance_mem (s : Arm64.State) : s.advancePC.mem = s.mem := rfl
private theorem advance_gpr (s : Arm64.State) (x : Arm64.Reg) :
    s.advancePC.readReg64 x = s.readReg64 x := rfl
private theorem advance_vec (s : Arm64.State) (r : BitVec 5) :
    s.advancePC.readVReg128 r = s.readVReg128 r := rfl
private theorem key_mem (s : Arm64.State) (v : BitVec 64) :
    (s.writeReg64 .x10 v).mem = s.mem := rfl
private theorem key_key (s : Arm64.State) (v : BitVec 64) :
    (s.writeReg64 .x10 v).readReg64 .x10 = v := rfl
private theorem key_vec (s : Arm64.State) (v : BitVec 64) (r : BitVec 5) :
    (s.writeReg64 .x10 v).readVReg128 r = s.readVReg128 r := rfl

private theorem prepare_mem (s : Arm64.State) : (prepare s).mem = s.mem := by
  simp only [prepare, rewired, revAt, loaded, Arm64.simdLoadRegs, advance_mem, key_mem, vwrite_mem]

private theorem prepare_key (s : Arm64.State) : (prepare s).readReg64 .x10 = s.readReg64 .x4 := by
  simp only [prepare, rewired, revAt, loaded, Arm64.simdLoadRegs, advance_gpr, key_key, vwrite_gpr]

private theorem prepare_status (s : Arm64.State) : (prepare s).status = s.status := by
  have vwrite (s : Arm64.State) (r : BitVec 5) (v : BitVec 128) :
      (s.writeVReg128 r v).status = s.status := rfl
  have gwrite (s : Arm64.State) (v : BitVec 64) :
      (s.writeReg64 .x10 v).status = s.status := rfl
  simp only [prepare, rewired, revAt, loaded, Arm64.simdLoadRegs, vwrite, gwrite,
    Crypto.ARM64.Imported.status_advance]

private theorem prepare_hash (s : Arm64.State) :
    ((prepare s).readVReg128 0, (prepare s).readVReg128 1) =
      (s.readVReg128 0, s.readVReg128 1) := by
  simp (config := { decide := true }) only [prepare, rewired, revAt, loaded, Arm64.simdLoadRegs,
    advance_vec, key_vec, vwrite_read, if_true, if_false]

private theorem prepare_saved (s : Arm64.State) :
    ((prepare s).readVReg128 2, (prepare s).readVReg128 3) =
      (s.readVReg128 0, s.readVReg128 1) := by
  simp (config := { decide := true }) only [prepare, rewired, revAt, loaded, Arm64.simdLoadRegs,
    advance_vec, key_vec, vwrite_read, if_true, if_false]

private theorem prepare_word_zero (s : Arm64.State) :
    (prepare s).readVReg128 4 =
      swapBlockLanes (s.mem.readSimdSized .Q128 (s.readReg64 .x2)) := by
  simp (config := { decide := true }) only [prepare, rewired, revAt, loaded, Arm64.simdLoadRegs,
    advance_vec, key_vec, vwrite_read, if_true, if_false]

private theorem prepare_word_one (s : Arm64.State) :
    (prepare s).readVReg128 5 =
      swapBlockLanes (s.mem.readSimdSized .Q128 (s.readReg64 .x2 + 16)) := by
  simp (config := { decide := true }) only [prepare, rewired, revAt, loaded, Arm64.simdLoadRegs,
    advance_vec, key_vec, vwrite_read, if_true, if_false]
  rfl

private theorem prepare_word_two (s : Arm64.State) :
    (prepare s).readVReg128 6 =
      swapBlockLanes (s.mem.readSimdSized .Q128 (s.readReg64 .x2 + 32)) := by
  simp (config := { decide := true }) only [prepare, rewired, revAt, loaded, Arm64.simdLoadRegs,
    advance_vec, key_vec, vwrite_read, if_true, if_false, BitVec.add_assoc]
  rfl

private theorem prepare_word_three (s : Arm64.State) :
    (prepare s).readVReg128 7 =
      swapBlockLanes (s.mem.readSimdSized .Q128 (s.readReg64 .x2 + 48)) := by
  simp (config := { decide := true }) only [prepare, rewired, revAt, loaded, Arm64.simdLoadRegs,
    advance_vec, key_vec, vwrite_read, if_true, if_false, BitVec.add_assoc]
  rfl

private theorem prepare_word (s : Arm64.State) (group : Fin 4) :
    (prepare s).readVReg128 (scheduleReg group.val) =
      swapBlockLanes (s.mem.readSimdSized .Q128
        (s.readReg64 .x2 + BitVec.ofNat 64 (16 * group.val))) := by
  fin_cases group
  · change (prepare s).readVReg128 4 =
      swapBlockLanes (s.mem.readSimdSized .Q128 (s.readReg64 .x2 + 0))
    exact (prepare_word_zero s).trans
      (congrArg (fun addr => swapBlockLanes (s.mem.readSimdSized .Q128 addr))
        (BitVec.add_zero (s.readReg64 .x2)).symm)
  · exact prepare_word_one s
  · exact prepare_word_two s
  · exact prepare_word_three s

/-- The complete contiguous compression body in the FEAT_SHA256 image.
The entry at 0x94 is the input-block load. The exit at 0x25c follows feed-forward. -/
theorem compression_words (s : Arm64.State) (input : Block) (initial : Spec.State)
    (working : (s.readVReg128 0, s.readVReg128 1) = pack initial.words)
    (readable : s.mem.canRead (s.readReg64 .x2) 64 = true)
    (inputWords : ∀ group : Fin 4,
      swapBlockLanes (s.mem.readSimdSized .Q128
        (s.readReg64 .x2 + BitVec.ofNat 64 (16 * group.val))) = scheduleGroup input (4 * group.val))
    (keysReadable : ∀ j < 16,
      s.mem.canRead (s.readReg64 .x4 + BitVec.ofNat 64 (16 * j)) 16 = true)
    (keysCorrect : ∀ j < 16,
      s.mem.readSimdSized .Q128 (s.readReg64 .x4 + BitVec.ofNat 64 (16 * j)) = constantGroup j) :
    ∃ out, runWords ((imageWords.toList.drop (0x94 / 4)).take ((0x25c - 0x94) / 4)) s =
        some out ∧ out.mem = s.mem ∧ out.status = s.status ∧
      (out.readVReg128 0, out.readVReg128 1) = pack (Spec.compression input initial).words := by
  let mid := prepare s
  have start : RoundsInvariant mid mid input initial 0 := by
    refine ⟨rfl, rfl, ?_, ?_, fun _ _ => rfl, (prepare_hash s).trans working⟩
    · exact (BitVec.add_zero _).symm
    · intro j _ hj _
      exact (prepare_word s ⟨j, hj⟩).trans (inputWords ⟨j, hj⟩)
  have kr (j : Nat) (bound : j < 16) :
      mid.mem.canRead (mid.readReg64 .x10 + BitVec.ofNat 64 (16 * j)) 16 = true := by
    rw [show mid.mem = s.mem from prepare_mem s, show mid.readReg64 .x10 = _ from prepare_key s]
    exact keysReadable j bound
  have kc (j : Nat) (bound : j < 16) :
      mid.mem.readSimdSized .Q128 (mid.readReg64 .x10 + BitVec.ofNat 64 (16 * j)) = constantGroup j := by
    rw [show mid.mem = s.mem from prepare_mem s, show mid.readReg64 .x10 = _ from prepare_key s]
    exact keysCorrect j bound
  obtain ⟨last, ran, result⟩ := rounds_prefix mid input initial start kr kc 16 (Nat.le_refl _)
  have hashSaved : (last.readVReg128 2, last.readVReg128 3) = pack initial.words :=
    (Prod.ext (result.saved 2 (Or.inl rfl)) (result.saved 3 (Or.inr rfl))).trans
      ((prepare_saved s).trans working)
  obtain ⟨out, finalRan, finalMem, finalStatus, finalHash⟩ := feed_forward last input initial result.working hashSaved
  refine ⟨out, ?_, finalMem.trans (result.memory.trans (prepare_mem s)),
    finalStatus.trans (result.status.trans (prepare_status s)), finalHash⟩
  have exactCode :
      (imageWords.toList.drop (0x94 / 4)).take ((0x25c - 0x94) / 4) =
        blockLoadWords ++ roundsCode 16 ++ feedForwardWords := by decide +kernel
  rw [exactCode, runWords_append, runWords_append, execute_prepare _ readable, Option.bind_some,
    show runWords (roundsCode 16) (prepare s) = some last from ran, Option.bind_some, finalRan]

end Crypto.ARM64.SHA
