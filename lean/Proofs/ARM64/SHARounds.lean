import Proofs.ARM64.ImportedCycles
import Models.ARM64SHA256SHAImage
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

namespace Crypto.ARM64.SHA

open Crypto.Reference.WordModel

/-- ARM's vector layout places the first word in the least significant lane. -/
def pack4 (a b c d : Word) : BitVec 128 := d ++ c ++ b ++ a

def pack (h : Hash) : BitVec 128 × BitVec 128 :=
  (pack4 h[0] h[1] h[2] h[3], pack4 h[4] h[5] h[6] h[7])

private theorem choose (x y z : Word) : Arm64.shaChoose32 x y z = Ch x y z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Arm64.shaChoose32, Ch, BitVec.getLsbD_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> decide

private theorem majority (x y z : Word) : Arm64.shaMajority32 x y z = Maj x y z := by
  rw [Arm64.shaMajority32, BitVec.or_comm]
  exact Round.maj_factored x y z

/-- One iteration of the imported evaluator's four-iteration loop. -/
def laneRound (xy : BitVec 128 × BitVec 128) (w : Word) : BitVec 128 × BitVec 128 :=
  let x := xy.1
  let y := xy.2
  let x0 := x.extractLsb' 0 32
  let x1 := x.extractLsb' 32 32
  let x2 := x.extractLsb' 64 32
  let x3 := x.extractLsb' 96 32
  let y0 := y.extractLsb' 0 32
  let y1 := y.extractLsb' 32 32
  let y2 := y.extractLsb' 64 32
  let y3 := y.extractLsb' 96 32
  let t := y3 + Arm64.sha256Sigma1 y0 + Arm64.shaChoose32 y0 y1 y2 + w
  (pack4 (t + Arm64.sha256Sigma0 x0 + Arm64.shaMajority32 x0 x1 x2) x0 x1 x2,
   pack4 (t + x3) y0 y1 y2)

theorem four_lanes (a b c d : Word) :
    (pack4 a b c d).extractLsb' 0 32 = a ∧
    (pack4 a b c d).extractLsb' 32 32 = b ∧
    (pack4 a b c d).extractLsb' 64 32 = c ∧
    (pack4 a b c d).extractLsb' 96 32 = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [pack4, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append] <;>
    split_ifs <;> first | omega | (congr 1; omega)

theorem laneRound_eq (h : Hash) (k w : Word) :
    laneRound (pack h) (k + w) = pack (Round.fipsRound h k w) := by
  rcases four_lanes h[0] h[1] h[2] h[3] with ⟨a,b,c,d⟩
  rcases four_lanes h[4] h[5] h[6] h[7] with ⟨e,f,g,j⟩
  simp only [laneRound, pack, a, b, c, d, e, f, g, j, choose, majority]
  have hs0 (x : Word) : Arm64.sha256Sigma0 x = bigSigma0 x := rfl
  have hs1 (x : Word) : Arm64.sha256Sigma1 x = bigSigma1 x := rfl
  simp [Round.fipsRound, hs0, hs1]
  constructor <;> congr 1 <;> ac_rfl

theorem sha256h_pair (h : Hash) (k0 k1 k2 k3 w0 w1 w2 w3 : Word) :
    let xy := pack h
    let wk := pack4 (k0 + w0) (k1 + w1) (k2 + w2) (k3 + w3)
    (Arm64.sha256Hash xy.1 xy.2 wk true, Arm64.sha256Hash xy.1 xy.2 wk false) =
      pack (Round.fipsRound (Round.fipsRound (Round.fipsRound (Round.fipsRound h k0 w0)
        k1 w1) k2 w2) k3 w3) := by
  dsimp only
  let wk := pack4 (k0 + w0) (k1 + w1) (k2 + w2) (k3 + w3)
  let result := laneRound (laneRound (laneRound (laneRound (pack h)
    (wk.extractLsb' 0 32)) (wk.extractLsb' 32 32))
      (wk.extractLsb' 64 32)) (wk.extractLsb' 96 32)
  change result = _
  rcases four_lanes (k0 + w0) (k1 + w1) (k2 + w2) (k3 + w3) with ⟨l0,l1,l2,l3⟩
  simp only [result, wk, l0, l1, l2, l3, laneRound_eq]

private theorem high96 (a b c d : Word) :
    (pack4 a b c d).extractLsb' 32 96 = d ++ c ++ b := by
  unfold pack4
  exact BitVec.extractLsb'_append_eq_left

private theorem reverse_or4 {n : Nat} (a b c d : BitVec n) :
    a ||| b ||| c ||| d = d ||| c ||| b ||| a := by
  ac_rfl

private theorem append_four (a b c d : Word) :
    d ++ (c ++ b ++ a) = pack4 a b c d := by
  have first : d ++ (c ++ b) = d ++ c ++ b :=
    BitVec.append_assoc' (x₁ := d) (x₂ := c) (x₃ := b)
  have outer : d ++ ((c ++ b) ++ a) = (d ++ (c ++ b)) ++ a :=
    BitVec.append_assoc' (x₁ := d) (x₂ := c ++ b) (x₃ := a)
  exact outer.trans (congrArg (fun (v : BitVec 96) => v ++ a) first)

private theorem pack4_shift (a b c d : Word) :
    ((0#128 ||| a.zeroExtend 128) ||| (b.zeroExtend 128 <<< 32) |||
      (c.zeroExtend 128 <<< 64) ||| (d.zeroExtend 128 <<< 96)) =
      pack4 a b c d := by
  have bits : (d ++ c ++ b ++ a).setWidth 128 = _ :=
    BitVec.setWidth_append_append_append_eq_shiftLeft_setWidth_or
  rw [BitVec.setWidth_eq] at bits
  unfold pack4
  simp only [BitVec.zeroExtend, BitVec.zero_or]
  rw [bits]
  exact reverse_or4 _ _ _ _

/-- SHA256SU0 computes the first partial sum for four schedule words. -/
theorem sha256su0 (a b c d e f g h : Word) :
    Arm64.evalCryptoSha2Reg 2 (pack4 a b c d) (pack4 e f g h) =
      .ok (pack4 (smallSigma0 b + a) (smallSigma0 c + b)
        (smallSigma0 d + c) (smallSigma0 e + d)) := by
  rcases four_lanes a b c d with ⟨a0,a1,a2,a3⟩
  rcases four_lanes b c d e with ⟨b0,b1,b2,b3⟩
  have slice : ((pack4 e f g h).extractLsb' 0 32 ++ (pack4 a b c d).extractLsb' 32 96)
      = pack4 b c d e := by
    rw [(four_lanes e f g h).1, high96]
    exact append_four b c d e
  change (Except.ok (List.range 4 |>.foldl (fun acc i =>
    let v := ((pack4 e f g h).extractLsb' 0 32 ++
      (pack4 a b c d).extractLsb' 32 96).extractLsb' (i * 32) 32
    acc ||| ((smallSigma0 v + (pack4 a b c d).extractLsb' (i * 32) 32).zeroExtend 128
      <<< (i * 32))) 0#128) : Except String (BitVec 128)) = _
  rw [slice]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
    List.foldl_append, List.foldl_nil]
  simp only [Nat.reduceMul, BitVec.shiftLeft_zero]
  change Except.ok (((0#128 ||| ((smallSigma0 ((pack4 b c d e).extractLsb' 0 32) +
    (pack4 a b c d).extractLsb' 0 32).zeroExtend 128)) |||
    ((smallSigma0 ((pack4 b c d e).extractLsb' 32 32) +
      (pack4 a b c d).extractLsb' 32 32).zeroExtend 128 <<< 32) |||
    ((smallSigma0 ((pack4 b c d e).extractLsb' 64 32) +
      (pack4 a b c d).extractLsb' 64 32).zeroExtend 128 <<< 64) |||
    ((smallSigma0 ((pack4 b c d e).extractLsb' 96 32) +
      (pack4 a b c d).extractLsb' 96 32).zeroExtend 128 <<< 96))) = _
  rw [a0,a1,a2,a3,b0,b1,b2,b3,pack4_shift]

/-- SHA256SU1 completes the four schedule words, with the last two consuming
the first two new words as required by the standard. -/
theorem sha256su1 (a b c d e f g h i j k l : Word) :
    Arm64.evalCryptoSha3Reg 6 (pack4 a b c d) (pack4 e f g h) (pack4 i j k l) =
      let r0 := smallSigma1 k + a + f
      let r1 := smallSigma1 l + b + g
      .ok (pack4 r0 r1 (smallSigma1 r0 + c + h) (smallSigma1 r1 + d + i)) := by
  rcases four_lanes a b c d with ⟨a0,a1,a2,a3⟩
  rcases four_lanes f g h i with ⟨b0,b1,b2,b3⟩
  rcases four_lanes i j k l with ⟨c0,_,c2,c3⟩
  have slice : ((pack4 i j k l).extractLsb' 0 32 ++ (pack4 e f g h).extractLsb' 32 96)
      = pack4 f g h i := by
    rw [c0, high96]
    exact append_four f g h i
  change Except.ok (
    let t := ((pack4 i j k l).extractLsb' 0 32 ++ (pack4 e f g h).extractLsb' 32 96)
    let r0 := smallSigma1 ((pack4 i j k l).extractLsb' 64 32) +
      (pack4 a b c d).extractLsb' 0 32 + t.extractLsb' 0 32
    let r1 := smallSigma1 ((pack4 i j k l).extractLsb' 96 32) +
      (pack4 a b c d).extractLsb' 32 32 + t.extractLsb' 32 32
    pack4 r0 r1 (smallSigma1 r0 + (pack4 a b c d).extractLsb' 64 32 + t.extractLsb' 64 32)
      (smallSigma1 r1 + (pack4 a b c d).extractLsb' 96 32 + t.extractLsb' 96 32)) = _
  simp only [slice, a0,a1,a2,a3,b0,b1,b2,b3,c2,c3]

open EthLib.Cryptography.Hash.Sha256

/-- Four consecutive words of the pinned recurrence in ARM64 lane order. -/
def scheduleGroup (input : Block) (i : Nat) : BitVec 128 :=
  pack4 (Spec.messageWord input i) (Spec.messageWord input (i + 1))
    (Spec.messageWord input (i + 2)) (Spec.messageWord input (i + 3))

theorem schedule_group_advance (input : Block) (i : Nat) :
    (Arm64.evalCryptoSha2Reg 2 (scheduleGroup input i) (scheduleGroup input (i + 4))).bind
      (fun sums => Arm64.evalCryptoSha3Reg 6 sums (scheduleGroup input (i + 8))
        (scheduleGroup input (i + 12))) = .ok (scheduleGroup input (i + 16)) := by
  let w := Spec.messageWord input
  have next (t : Nat) :
      w (t + 16) = smallSigma1 (w (t + 14)) + (smallSigma0 (w (t + 1)) + w t) + w (t + 9) := by
    change Spec.messageWord input (t + 16) = _
    conv_lhs => rw [Spec.messageWord]
    rw [dif_neg (by omega : ¬ t + 16 < 16)]
    simp only [show t + 16 - 16 = t by omega, show t + 16 - 15 = t + 1 by omega,
      show t + 16 - 7 = t + 9 by omega, show t + 16 - 2 = t + 14 by omega]
    dsimp only [w, Crypto.Reference.WordModel.smallSigma0, Crypto.Reference.WordModel.smallSigma1]
    ac_rfl
  simp only [scheduleGroup, sha256su0, sha256su1, Except.bind]
  change Except.ok (pack4 _ _ _ _) = Except.ok (pack4 (w (i + 16)) (w (i + 16 + 1))
    (w (i + 16 + 2)) (w (i + 16 + 3)))
  simp only [Nat.add_assoc, Nat.reduceAdd]
  have n0 := next i
  have n1 := next (i + 1)
  have n2 := next (i + 2)
  have n3 := next (i + 3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at n0 n1 n2 n3
  rw [n3, n2, n1, n0]

def packedAdd (left right : BitVec 128) : BitVec 128 :=
  Arm64.zipSimdLanes true 32 left right (· + ·)

private theorem lane_mask (x : BitVec 128) :
    x &&& ((1#128 <<< 32) - 1#128) = (x.setWidth 32).setWidth 128 := by
  have mask : ((1#128 <<< 32) - 1#128) = (BitVec.allOnes 32).setWidth 128 := rfl
  rw [mask, BitVec.and_setWidth_allOnes 96 32]
  have join : ((0#96) ++ x.setWidth 32).setWidth 128 = _ :=
    BitVec.setWidth_append_eq_shiftLeft_setWidth_or
  rw [BitVec.setWidth_eq] at join
  simpa only [BitVec.setWidth_zero, BitVec.zero_shiftLeft, BitVec.zero_or] using join

private theorem add_lane_mask (x y : BitVec 128) :
    ((x &&& ((1#128 <<< 32) - 1#128)) + (y &&& ((1#128 <<< 32) - 1#128))) &&&
      ((1#128 <<< 32) - 1#128) =
        (x.setWidth 32 + y.setWidth 32).setWidth 128 := by
  simp only [lane_mask, BitVec.setWidth_add _ _ (by decide : 32 ≤ 128),
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 128), BitVec.setWidth_eq]

theorem packedAdd_eq (a b c d e f g h : Word) :
    packedAdd (pack4 a b c d) (pack4 e f g h) =
      pack4 (a + e) (b + f) (c + g) (d + h) := by
  simp only [packedAdd, Arm64.zipSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, pure_bind, List.forIn_pure_yield_eq_foldl, bind_pure, Id.run_pure]
  change (List.range' 0 4 1).foldl _ 0 = _
  simp only [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil,
    Nat.reduceAdd, Nat.reduceMul, add_lane_mask, BitVec.setWidth_ushiftRight_eq_extractLsb]
  obtain ⟨l0, l1, l2, l3⟩ := four_lanes a b c d
  obtain ⟨r0, r1, r2, r3⟩ := four_lanes e f g h
  rw [l0, l1, l2, l3, r0, r1, r2, r3]
  simpa only [BitVec.shiftLeft_zero] using pack4_shift (a + e) (b + f) (c + g) (d + h)

open Crypto.ARM64.Imported (runWords runWords_decode runDecoded)

private theorem read_v_write (s : Arm64.State) (i j : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 i v).readVReg128 j = if j = i then v else s.readVReg128 j := rfl

private theorem read_v_next (s : Arm64.State) (i : BitVec 5) :
    s.advancePC.readVReg128 i = s.readVReg128 i := rfl

private theorem next_v_write (s : Arm64.State) (i : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 i v).advancePC = s.advancePC.writeVReg128 i v := rfl

/-- The MOV/SHA256H/SHA256H2 sequence shared by all round groups. -/
def roundWords : List (BitVec 32) := [0x4ea01c11, 0x5e104020, 0x5e105221]

def roundOffset (group : Nat) : Nat :=
  0xb4 + min group 12 * 28 + (group - 12) * 20 + (if group < 12 then 16 else 8)

/-- Every round group in the recorded image ends with the same three words. -/
theorem round_words_in_image (group : Fin 16) :
    (imageWords.toList.drop (roundOffset group.val / 4)).take 3 = roundWords := by
  have h := group.isLt
  cases group with
  | mk val bound =>
    interval_cases val <;> dsimp only <;> decide +kernel

private theorem round_words_decode : roundWords.mapM Arm64.decode = some [
    .simdThreeSame true false 2 0 3 0 17,
    .cryptoSha3Reg 4 16 1 0,
    .cryptoSha3Reg 5 16 17 1] := by decide +kernel

def scheduleReg (group : Nat) : BitVec 5 := BitVec.ofNat 5 (4 + group % 4)

def roundSetup (group : Fin 16) : List Arm64.Instr :=
  [.simdLdSt1Multi true true 2 1 .x10 true 31 18,
    .simdThreeSame true false 2 18 16 (scheduleReg group.val) 16] ++
  (if group.val < 12 then
    [.cryptoSha2Reg 2 (scheduleReg (group.val + 1)) (scheduleReg group.val),
      .cryptoSha3Reg 6 (scheduleReg (group.val + 3)) (scheduleReg (group.val + 2))
        (scheduleReg group.val)] else [])

def roundSetupWords (group : Fin 16) : List (BitVec 32) :=
  let start := 0xb4 + min group.val 12 * 28 + (group.val - 12) * 20
  (imageWords.toList.drop (start / 4)).take (if group.val < 12 then 4 else 2)

theorem round_setup_decode (group : Fin 16) :
    (roundSetupWords group).mapM Arm64.decode = some (roundSetup group) := by
  fin_cases group <;> decide +kernel

theorem step_key_load (s : Arm64.State)
    (readable : s.mem.canRead (s.readReg64 .x10) 16 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.simdLdSt1Multi true true 2 1 .x10 true 31 18) s =
      ((s.writeVReg128 18 (s.mem.readSimdSized .Q128 (s.readReg64 .x10)))
        |>.writeReg64 .x10 (s.readReg64 .x10 + 16)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.checkRegSPAligned, Arm64.SimdMemSize.ofQ,
    Arm64.SimdMemSize.bytes, Arm64.simdLoadRegs, readable]

theorem step_add (s : Arm64.State) (d n m : BitVec 5) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.simdThreeSame true false 2 m 16 n d) s =
      (s.writeVReg128 d (packedAdd (s.readVReg128 n) (s.readVReg128 m))).advancePC := rfl

private theorem key_load_add (s : Arm64.State) (group : Nat)
    (k0 k1 k2 k3 w0 w1 w2 w3 : Word)
    (readable : s.mem.canRead (s.readReg64 .x10) 16 = true)
    (constants : s.mem.readSimdSized .Q128 (s.readReg64 .x10) = pack4 k0 k1 k2 k3)
    (schedule : s.readVReg128 (scheduleReg group) = pack4 w0 w1 w2 w3) :
    runDecoded [.simdLdSt1Multi true true 2 1 .x10 true 31 18,
       .simdThreeSame true false 2 18 16 (scheduleReg group) 16] s =
      ((s.writeVReg128 18 (pack4 k0 k1 k2 k3)
        |>.writeReg64 .x10 (s.readReg64 .x10 + 16)).advancePC
        |>.writeVReg128 16 (pack4 (k0 + w0) (k1 + w1) (k2 + w2) (k3 + w3))).advancePC := by
  have neq : scheduleReg group ≠ (18 : BitVec 5) := by
    intro eq
    have n := congrArg BitVec.toNat eq
    simp only [scheduleReg, BitVec.toNat_ofNat, show (18 : BitVec 5).toNat = 18 by rfl] at n
    have small : group % 4 < 4 := Nat.mod_lt _ (by decide)
    omega
  have read_after_gpr (a : Arm64.State) (v : BitVec 64) (r : BitVec 5) :
      (a.writeReg64 .x10 v).readVReg128 r = a.readVReg128 r := rfl
  simp only [runDecoded, step_key_load s readable, step_add, constants, read_v_next,
    read_after_gpr, read_v_write, if_neg neq, if_true, schedule, packedAdd_eq,
    BitVec.add_comm]

private theorem scheduleReg_ne (g : Nat) (shift : Nat) (low : 0 < shift) (high : shift < 4) :
    scheduleReg (g + shift) ≠ scheduleReg g := by
  intro eq
  have n := congrArg BitVec.toNat eq
  simp only [scheduleReg, BitVec.toNat_ofNat] at n
  omega

theorem step_schedule0 (s : Arm64.State) (d n : BitVec 5) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.cryptoSha2Reg 2 n d) s =
      Arm64.applySimdResult s d (Arm64.evalCryptoSha2Reg 2 (s.readVReg128 d) (s.readVReg128 n)) := rfl

theorem step_schedule1 (s : Arm64.State) (d n m : BitVec 5) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.cryptoSha3Reg 6 m n d) s =
      Arm64.applySimdResult s d
        (Arm64.evalCryptoSha3Reg 6 (s.readVReg128 d) (s.readVReg128 n) (s.readVReg128 m)) := rfl

theorem schedule_update (s : Arm64.State) (input : Block) (group i : Nat)
    (v0 : s.readVReg128 (scheduleReg group) = scheduleGroup input i)
    (v1 : s.readVReg128 (scheduleReg (group + 1)) = scheduleGroup input (i + 4))
    (v2 : s.readVReg128 (scheduleReg (group + 2)) = scheduleGroup input (i + 8))
    (v3 : s.readVReg128 (scheduleReg (group + 3)) = scheduleGroup input (i + 12)) :
    runDecoded [.cryptoSha2Reg 2 (scheduleReg (group + 1)) (scheduleReg group),
      .cryptoSha3Reg 6 (scheduleReg (group + 3)) (scheduleReg (group + 2)) (scheduleReg group)] s =
      s.advancePC.advancePC.writeVReg128 (scheduleReg group) (scheduleGroup input (i + 16)) := by
  obtain ⟨sum, computed⟩ :
      ∃ sum, Arm64.evalCryptoSha2Reg 2 (scheduleGroup input i) (scheduleGroup input (i + 4)) =
        .ok sum := by
    simp only [scheduleGroup, sha256su0]
    exact ⟨_, rfl⟩
  have schedule := schedule_group_advance input i
  rw [computed] at schedule
  change Arm64.evalCryptoSha3Reg 6 sum (scheduleGroup input (i + 8))
    (scheduleGroup input (i + 12)) = _ at schedule
  simp only [runDecoded, step_schedule0, step_schedule1, v0, v1, computed, Arm64.applySimdResult,
    read_v_next, read_v_write, if_true, if_neg (scheduleReg_ne group 2 (by decide) (by decide)),
    if_neg (scheduleReg_ne group 3 (by decide) (by decide)), v2, v3, schedule, next_v_write]
  simp [Arm64.State.writeVReg128, Arm64.VRegFile.write]
  funext r
  by_cases eq : r = scheduleReg group <;> simp [eq]

private theorem step_mov_v17 (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.simdThreeSame true false 2 0 3 0 17) s =
      (s.writeVReg128 17 (s.readVReg128 0 ||| s.readVReg128 0)).advancePC := rfl

theorem step_sha_h (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.cryptoSha3Reg 4 16 1 0) s =
      (s.writeVReg128 0 (Arm64.sha256Hash
        (s.readVReg128 0) (s.readVReg128 1) (s.readVReg128 16) true)).advancePC := rfl

theorem step_sha_h2 (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.cryptoSha3Reg 5 16 17 1) s =
      (s.writeVReg128 1 (Arm64.sha256Hash
        (s.readVReg128 17) (s.readVReg128 1) (s.readVReg128 16) false)).advancePC := rfl

theorem round_words_execute (s : Arm64.State) (h : Hash) (k0 k1 k2 k3 w0 w1 w2 w3 : Word)
    (v0 : s.readVReg128 0 = (pack h).1)
    (v1 : s.readVReg128 1 = (pack h).2)
    (v16 : s.readVReg128 16 = pack4 (k0 + w0) (k1 + w1) (k2 + w2) (k3 + w3)) :
    let h' := pack (Round.fipsRound (Round.fipsRound (Round.fipsRound (Round.fipsRound
      h k0 w0) k1 w1) k2 w2) k3 w3)
    runWords roundWords s = some (s.advancePC.advancePC.advancePC
      |>.writeVReg128 17 (pack h).1 |>.writeVReg128 0 h'.1 |>.writeVReg128 1 h'.2) := by
  rw [runWords_decode, round_words_decode]
  have result := sha256h_pair h k0 k1 k2 k3 w0 w1 w2 w3
  dsimp only at result ⊢
  have hi := congrArg Prod.fst result
  have lo := congrArg Prod.snd result
  dsimp only at hi lo
  simp (config := { decide := true }) only [Option.map_some, runDecoded,
    step_mov_v17, step_sha_h, step_sha_h2, read_v_write, read_v_next,
    next_v_write, v0, v1, v16, BitVec.or_self, if_true, if_false, hi, lo]


def roundGroupCode (group : Fin 16) : List (BitVec 32) := roundSetupWords group ++ roundWords

theorem round_group_in_image (group : Fin 16) :
    let start := 0xb4 + min group.val 12 * 28 + (group.val - 12) * 20
    (imageWords.toList.drop (start / 4)).take (if group.val < 12 then 7 else 5) =
      roundGroupCode group := by
  fin_cases group <;> decide +kernel

private theorem runDecoded_append (xs ys : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (xs ++ ys) s = runDecoded ys (runDecoded xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    exact ih (Arm64.execInstWithSvc Arm64.noSyscalls x s)

private theorem scheduleReg_not_fixed (g : Nat) :
    scheduleReg g ≠ (0 : BitVec 5) ∧ scheduleReg g ≠ 1 ∧ scheduleReg g ≠ 16 ∧ scheduleReg g ≠ 18 := by
  have value : (scheduleReg g).toNat = 4 + g % 4 := by
    simp only [scheduleReg, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := Nat.mod_lt g (by decide : 0 < 4); omega)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro eq <;> rw [eq] at value
  all_goals
    have lo : 4 ≤ 4 + g % 4 := by omega
    have hi : 4 + g % 4 < 8 := by have := Nat.mod_lt g (by decide : 0 < 4); omega
    first
    | change 0 = _ at value
    | change 1 = _ at value
    | change 16 = _ at value
    | change 18 = _ at value
    omega

private def keyed (s : Arm64.State) (k wk : BitVec 128) : Arm64.State :=
  ((s.writeVReg128 18 k |>.writeReg64 .x10 (s.readReg64 .x10 + 16)).advancePC
    |>.writeVReg128 16 wk).advancePC

private theorem keyed_preserves (s : Arm64.State) (k wk : BitVec 128) (r : BitVec 5)
    (n16 : r ≠ 16) (n18 : r ≠ 18) :
    (keyed s k wk).readVReg128 r = s.readVReg128 r := by
  have gpr (a : Arm64.State) (v : BitVec 64) :
      (a.writeReg64 .x10 v).readVReg128 r = a.readVReg128 r := rfl
  simp only [keyed, read_v_next, read_v_write, if_neg n16, if_neg n18, gpr]

private theorem keyed_has_work (s : Arm64.State) (k wk : BitVec 128) :
    (keyed s k wk).readVReg128 16 = wk := rfl

private def advancedSchedule (s : Arm64.State) (group : Nat) (words : BitVec 128) : Arm64.State :=
  s.advancePC.advancePC.writeVReg128 (scheduleReg group) words

private theorem advancedSchedule_preserves (s : Arm64.State) (group : Nat) (words : BitVec 128)
    (r : BitVec 5) (neq : r ≠ scheduleReg group) :
    (advancedSchedule s group words).readVReg128 r = s.readVReg128 r := by
  simp only [advancedSchedule, read_v_write, if_neg neq, read_v_next]

private def groupKey (s : Arm64.State) (input : Block) (group : Nat)
    (k0 k1 k2 k3 : Word) : Arm64.State :=
  let t := 4 * group
  let w := Spec.messageWord input
  keyed s (pack4 k0 k1 k2 k3) (pack4 (k0 + w t) (k1 + w (t + 1)) (k2 + w (t + 2)) (k3 + w (t + 3)))

private theorem group_key_reads (s : Arm64.State) (input : Block) (group : Nat)
    (k0 k1 k2 k3 : Word) (r : BitVec 5) (n16 : r ≠ 16) (n18 : r ≠ 18) :
    (groupKey s input group k0 k1 k2 k3).readVReg128 r = s.readVReg128 r :=
  keyed_preserves _ _ _ _ n16 n18

private def ready (s : Arm64.State) (input : Block) (group : Nat) (k0 k1 k2 k3 : Word) :
    Arm64.State :=
  let key := groupKey s input group k0 k1 k2 k3
  if group < 12 then advancedSchedule key group (scheduleGroup input (4 * group + 16)) else key

private theorem ready_preserves_work (s : Arm64.State) (input : Block) (group : Nat)
    (k0 k1 k2 k3 : Word) (r : BitVec 5) (r0 : r = 0 ∨ r = 1) :
    (ready s input group k0 k1 k2 k3).readVReg128 r = s.readVReg128 r := by
  have atKey : (groupKey s input group k0 k1 k2 k3).readVReg128 r = s.readVReg128 r := by
    rcases r0 with rfl | rfl <;> exact group_key_reads _ _ _ _ _ _ _ _ (by decide) (by decide)
  have nr : r ≠ scheduleReg group := by
    rcases r0 with rfl | rfl
    · exact (scheduleReg_not_fixed group).1.symm
    · exact (scheduleReg_not_fixed group).2.1.symm
  unfold ready
  split
  · exact (advancedSchedule_preserves _ _ _ _ nr).trans atKey
  · exact atKey

private theorem ready_has_key (s : Arm64.State) (input : Block) (group : Nat) (k0 k1 k2 k3 : Word) :
    let t := 4 * group
    let w := Spec.messageWord input
    (ready s input group k0 k1 k2 k3).readVReg128 16 =
      pack4 (k0 + w t) (k1 + w (t + 1)) (k2 + w (t + 2)) (k3 + w (t + 3)) := by
  dsimp only
  unfold ready
  split
  · exact (advancedSchedule_preserves _ _ _ _ (scheduleReg_not_fixed group).2.2.1.symm).trans
      (keyed_has_work _ _ _)
  · exact keyed_has_work _ _ _

set_option maxHeartbeats 1000000 in
private theorem round_setup_exec (group : Fin 16) (s : Arm64.State) (input : Block) (k0 k1 k2 k3 : Word)
    (readable : s.mem.canRead (s.readReg64 .x10) 16 = true)
    (constants : s.mem.readSimdSized .Q128 (s.readReg64 .x10) = pack4 k0 k1 k2 k3)
    (w0 : s.readVReg128 (scheduleReg group.val) = scheduleGroup input (4 * group.val))
    (w1 : group.val < 12 →
      s.readVReg128 (scheduleReg (group.val + 1)) = scheduleGroup input (4 * group.val + 4))
    (w2 : group.val < 12 →
      s.readVReg128 (scheduleReg (group.val + 2)) = scheduleGroup input (4 * group.val + 8))
    (w3 : group.val < 12 →
      s.readVReg128 (scheduleReg (group.val + 3)) = scheduleGroup input (4 * group.val + 12)) :
    runWords (roundSetupWords group) s = some (ready s input group.val k0 k1 k2 k3) := by
  let t := 4 * group.val
  let w := Spec.messageWord input
  have kt : runDecoded [.simdLdSt1Multi true true 2 1 .x10 true 31 18,
      .simdThreeSame true false 2 18 16 (scheduleReg group.val) 16] s =
      groupKey s input group.val k0 k1 k2 k3 :=
    key_load_add s group.val k0 k1 k2 k3 (w t) (w (t + 1)) (w (t + 2)) (w (t + 3))
      readable constants w0
  rw [runWords_decode, round_setup_decode, Option.map_some, roundSetup, runDecoded_append, kt]
  have reads (j : Nat) :
      (groupKey s input group.val k0 k1 k2 k3).readVReg128 (scheduleReg j) =
        s.readVReg128 (scheduleReg j) :=
    group_key_reads _ _ _ _ _ _ _ (scheduleReg j) (scheduleReg_not_fixed j).2.2.1 (scheduleReg_not_fixed j).2.2.2
  unfold ready
  split
  · rename_i early
    rw [schedule_update _ input group.val t ((reads _).trans w0)
      ((reads _).trans (w1 early)) ((reads _).trans (w2 early)) ((reads _).trans (w3 early))]
    rfl
  · rfl

def groupOutput (group : Fin 16) (s : Arm64.State) (input : Block) (h : Hash)
    (k0 k1 k2 k3 : Word) : Arm64.State :=
  let t := 4 * group.val
  let w := Spec.messageWord input
  let h' := pack (Round.fipsRound (Round.fipsRound (Round.fipsRound (Round.fipsRound h k0
    (w t)) k1 (w (t + 1))) k2 (w (t + 2))) k3 (w (t + 3)))
  (ready s input group.val k0 k1 k2 k3).advancePC.advancePC.advancePC
    |>.writeVReg128 17 (pack h).1 |>.writeVReg128 0 h'.1 |>.writeVReg128 1 h'.2

theorem group_output_working (group : Fin 16) (s : Arm64.State) (input : Block) (h : Hash)
    (k0 k1 k2 k3 : Word) :
    let t := 4 * group.val
    let w := Spec.messageWord input
    let h' := pack (Round.fipsRound (Round.fipsRound (Round.fipsRound (Round.fipsRound h k0
      (w t)) k1 (w (t + 1))) k2 (w (t + 2))) k3 (w (t + 3)))
    ((groupOutput group s input h k0 k1 k2 k3).readVReg128 0,
      (groupOutput group s input h k0 k1 k2 k3).readVReg128 1) = h' := rfl

theorem group_output_mem (group : Fin 16) (s : Arm64.State) (input : Block) (h : Hash)
    (k0 k1 k2 k3 : Word) :
    (groupOutput group s input h k0 k1 k2 k3).mem = s.mem := by
  unfold groupOutput ready
  dsimp only
  split <;> rfl

theorem group_output_status (group : Fin 16) (s : Arm64.State) (input : Block) (h : Hash)
    (k0 k1 k2 k3 : Word) :
    (groupOutput group s input h k0 k1 k2 k3).status = s.status := by
  unfold groupOutput ready
  dsimp only
  split <;> rfl

theorem group_output_key (group : Fin 16) (s : Arm64.State) (input : Block) (h : Hash)
    (k0 k1 k2 k3 : Word) :
    (groupOutput group s input h k0 k1 k2 k3).readReg64 .x10 = s.readReg64 .x10 + 16 := by
  unfold groupOutput ready
  dsimp only
  split <;> rfl

theorem group_output_saved (group : Fin 16) (s : Arm64.State) (input : Block) (h : Hash)
    (k0 k1 k2 k3 : Word) (r : BitVec 5) (saved : r = 2 ∨ r = 3) :
    (groupOutput group s input h k0 k1 k2 k3).readVReg128 r = s.readVReg128 r := by
  have neq : r ≠ scheduleReg group.val := by
    intro equal
    have n := congrArg BitVec.toNat equal
    rcases saved with rfl | rfl
    · change 2 = (4 + group.val % 4) % 32 at n
      omega
    · change 3 = (4 + group.val % 4) % 32 at n
      omega
  have n0 : r ≠ 0 := by rcases saved with rfl | rfl <;> decide
  have n1 : r ≠ 1 := by rcases saved with rfl | rfl <;> decide
  have n16 : r ≠ 16 := by rcases saved with rfl | rfl <;> decide
  have n17 : r ≠ 17 := by rcases saved with rfl | rfl <;> decide
  have n18 : r ≠ 18 := by rcases saved with rfl | rfl <;> decide
  unfold groupOutput
  simp only [read_v_write, read_v_next, if_neg n0, if_neg n1, if_neg n17]
  unfold ready
  split
  · exact (advancedSchedule_preserves _ _ _ _ neq).trans (group_key_reads _ _ _ _ _ _ _ _ n16 n18)
  · exact group_key_reads _ _ _ _ _ _ _ _ n16 n18

theorem group_output_schedule (group : Fin 16) (s : Arm64.State) (input : Block) (h : Hash)
    (k0 k1 k2 k3 : Word) (slot : Nat) :
    (groupOutput group s input h k0 k1 k2 k3).readVReg128 (scheduleReg slot) =
      if group.val < 12 && scheduleReg slot == scheduleReg group.val then
        scheduleGroup input (4 * group.val + 16) else s.readVReg128 (scheduleReg slot) := by
  obtain ⟨n0, n1, n16, n18⟩ := scheduleReg_not_fixed slot
  have n17 : scheduleReg slot ≠ (17 : BitVec 5) := by
    intro equal
    have hn := congrArg BitVec.toNat equal
    change (4 + slot % 4) % 32 = 17 at hn
    omega
  unfold groupOutput ready
  dsimp only
  by_cases early : group.val < 12
  · simp only [if_pos early, read_v_write, read_v_next, if_neg n0, if_neg n1, if_neg n17,
      advancedSchedule, group_key_reads _ _ _ _ _ _ _ _ n16 n18]
    by_cases same : scheduleReg slot = scheduleReg group.val <;> simp [early, same]
  · simp only [if_neg early, read_v_write, read_v_next, if_neg n0, if_neg n1, if_neg n17,
      group_key_reads _ _ _ _ _ _ _ _ n16 n18]
    simp [early]

/-- Execute the exact group, including the load of four constants, its
schedule update when present, and four consecutive FIPS rounds. -/
theorem round_group_execute (group : Fin 16) (s : Arm64.State) (input : Block) (h : Hash)
    (k0 k1 k2 k3 : Word)
    (readable : s.mem.canRead (s.readReg64 .x10) 16 = true)
    (constants : s.mem.readSimdSized .Q128 (s.readReg64 .x10) = pack4 k0 k1 k2 k3)
    (w0 : s.readVReg128 (scheduleReg group.val) = scheduleGroup input (4 * group.val))
    (w1 : group.val < 12 →
      s.readVReg128 (scheduleReg (group.val + 1)) = scheduleGroup input (4 * group.val + 4))
    (w2 : group.val < 12 →
      s.readVReg128 (scheduleReg (group.val + 2)) = scheduleGroup input (4 * group.val + 8))
    (w3 : group.val < 12 →
      s.readVReg128 (scheduleReg (group.val + 3)) = scheduleGroup input (4 * group.val + 12))
    (v0 : s.readVReg128 0 = (pack h).1) (v1 : s.readVReg128 1 = (pack h).2) :
    runWords (roundGroupCode group) s = some (groupOutput group s input h k0 k1 k2 k3) := by
  unfold groupOutput
  dsimp only
  rw [roundGroupCode, Crypto.ARM64.Imported.runWords_append,
    round_setup_exec _ _ _ _ _ _ _ readable constants w0 w1 w2 w3, Option.bind_some]
  exact round_words_execute _ h _ _ _ _ _ _ _ _
    ((ready_preserves_work _ _ _ _ _ _ _ 0 (Or.inl rfl)).trans v0)
    ((ready_preserves_work _ _ _ _ _ _ _ 1 (Or.inr rfl)).trans v1)
    (ready_has_key _ _ _ _ _ _ _)

end Crypto.ARM64.SHA
