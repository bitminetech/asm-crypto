import Proofs.ChaCha20.KernelBV
import Proofs.ChaCha20.X86Code
import Proofs.ChaCha20.Round
import Std.Tactic.BVDecide

namespace Crypto.ChaCha20.X86_64

open X86
open EthLib.Base (rotl32)
open EthLib.Cryptography.ChaCha20Poly1305 (State quarterRound quarterRoundState doubleRound)

abbrev Lane := Fin 4

private theorem lane_cases (i : Lane) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
  by
    have hi := i.isLt
    have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases h with e | e | e | e
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Or.inl (Fin.ext e))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext e)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext e)))

private theorem lane_one : (1 : Lane).val = 1 := rfl
private theorem lane_two : (2 : Lane).val = 2 := rfl
private theorem lane_three : (3 : Lane).val = 3 := rfl

def lane (v : BitVec 128) (i : Lane) : UInt32 :=
  UInt32.ofBitVec (v.extractLsb' (32 * i.val) 32)

private def packWords (a b c d : BitVec 32) : BitVec 128 :=
  (((0#128 ||| (a.setWidth 128 <<< (0 : Nat))) ||| (b.setWidth 128 <<< (32 : Nat))) |||
    (c.setWidth 128 <<< (64 : Nat))) ||| (d.setWidth 128 <<< (96 : Nat))

set_option maxHeartbeats 1600000 in
private theorem lane_pack (a b c d : BitVec 32) (i : Lane) :
    (lane (packWords a b c d) i).toBitVec =
      match i.val with
      | 0 => a
      | 1 => b
      | 2 => c
      | _ => d := by
  rcases lane_cases i with rfl | rfl | rfl | rfl <;>
    simp only [lane, packWords, UInt32.toBitVec_ofBitVec, lane_one, lane_two, lane_three,
      Fin.val_zero, Nat.reduceMul] <;> bv_kernel

theorem lane_add (a b : BitVec 128) (i : Lane) :
    lane (vbinApply .addd a b) i = lane a i + lane b i := by
  let sum (n : Nat) := a.extractLsb' (32 * n) 32 + b.extractLsb' (32 * n) 32
  have shape : vbinApply .addd a b = packWords (sum 0) (sum 1) (sum 2) (sum 3) := rfl
  apply UInt32.toBitVec_inj.mp
  rw [shape, lane_pack, UInt32.toBitVec_add]
  rcases lane_cases i with rfl | rfl | rfl | rfl <;> rfl

private theorem lane_xor (a b : BitVec 128) (i : Lane) :
    lane (vbinApply .xor a b) i = lane a i ^^^ lane b i := by
  apply UInt32.toBitVec_inj.mp
  rcases lane_cases i with rfl | rfl | rfl | rfl <;> simp (config := { autoUnfold := true }) only [lane, UInt32.toBitVec_xor, UInt32.toBitVec_ofBitVec, vbinApply] <;> bv_kernel

private def shiftPair : Rotation → BitVec 8 × BitVec 8
  | .by16 => (16, 16)
  | .by12 => (12, 20)
  | .by8 => (8, 24)
  | .by7 => (7, 25)

private theorem lane_or (a b : BitVec 128) (i : Lane) :
    (lane (a ||| b) i).toBitVec = (lane a i).toBitVec ||| (lane b i).toBitVec := by
  rcases lane_cases i with rfl | rfl | rfl | rfl <;>
    simp only [lane, UInt32.toBitVec_ofBitVec, lane_one, lane_two, lane_three,
      Fin.val_zero, Nat.reduceMul] <;> bv_kernel

private theorem lane_transform (f : BitVec 32 → BitVec 32) (a : BitVec 128) (i : Lane) :
    (lane (vlanes1 32 f a) i).toBitVec = f (lane a i).toBitVec := by
  let t (n : Nat) := f (a.extractLsb' (32 * n) 32)
  have shape : vlanes1 32 f a = packWords (t 0) (t 1) (t 2) (t 3) := rfl
  rw [shape, lane_pack]
  rcases lane_cases i with rfl | rfl | rfl | rfl <;> rfl

private theorem lane_rotate (a : BitVec 128) (i : Lane) (r : Rotation) :
    lane (vbinApply .or
      (vshiftApply .sll .w32 a (shiftPair r).1.toNat)
      (vshiftApply .srl .w32 a (shiftPair r).2.toNat)) i =
      rotl32 (lane a i) r.left := by
  let l := (shiftPair r).1.toNat
  let k := (shiftPair r).2.toNat
  have leftBounds : l < 32 := by cases r <;> decide
  have rightBounds : k < 32 := by cases r <;> decide
  have left (w : BitVec 32) : vshiftLane .sll 32 w l = w <<< l := by
    simp [vshiftLane, Nat.not_le_of_lt leftBounds]
  have right (w : BitVec 32) : vshiftLane .srl 32 w k = w >>> k := by
    simp [vshiftLane, Nat.not_le_of_lt rightBounds]
  apply UInt32.toBitVec_inj.mp
  change (lane (vlanes1 32 (fun w => vshiftLane .sll 32 w l) a |||
    vlanes1 32 (fun w => vshiftLane .srl 32 w k) a) i).toBitVec = _
  rw [lane_or, lane_transform, lane_transform, left, right]
  cases r <;> rfl

inductive Shuffle where
  | by1 | by2 | by3
  deriving DecidableEq

def Shuffle.code : Shuffle → BitVec 8
  | .by1 => 0x39
  | .by2 => 0x4e
  | .by3 => 0x93

def Shuffle.index : Shuffle → Nat
  | .by1 => 1
  | .by2 => 2
  | .by3 => 3

private theorem lane_shuffle (a : BitVec 128) (i : Lane) (p : Shuffle) :
    lane (vshufApply .d a p.code) i = lane a (Fin.ofNat 4 (i.val + p.index)) := by
  let word (n : Nat) := a.extractLsb' (32 * ((n + p.index) % 4)) 32
  have shape : vshufApply .d a p.code = packWords (word 0) (word 1) (word 2) (word 3) := by
    cases p <;> rfl
  apply UInt32.toBitVec_inj.mp
  rw [shape, lane_pack]
  rcases lane_cases i with rfl | rfl | rfl | rfl <;> rfl

/-- The two shifts use different XMM registers and are joined by POR.
Only XMM4 is used as a temporary in the round. -/
inductive VecOp where
  | add (dst src : XmmReg)
  | xor (dst src : XmmReg)
  | rotate (dst : XmmReg) (count : Rotation)
  | shuffle (dst : XmmReg) (positions : Shuffle)

def VecOp.instructions : VecOp → List Instr
  | .add d s => [⟨.vbin .addd d s, 4⟩]
  | .xor d s => [⟨.vbin .xor d s, 4⟩]
  | .rotate d r =>
    let (left, right) := shiftPair r
    [⟨.vmov .dqa .x4 d, 4⟩, ⟨.vshifti .sll .w32 d left, 5⟩,
      ⟨.vshifti .srl .w32 .x4 right, 5⟩, ⟨.vbin .or d .x4, 4⟩]
  | .shuffle d p => [⟨.vshuf .d d d p.code, 5⟩]

def quarterOps : List VecOp :=
  [.add .x0 .x1, .xor .x3 .x0, .rotate .x3 .by16,
   .add .x2 .x3, .xor .x1 .x2, .rotate .x1 .by12,
   .add .x0 .x1, .xor .x3 .x0, .rotate .x3 .by8,
   .add .x2 .x3, .xor .x1 .x2, .rotate .x1 .by7]

def diagonalOps : List VecOp := [.shuffle .x1 .by1, .shuffle .x2 .by2, .shuffle .x3 .by3]

def undoDiagonalOps : List VecOp := [.shuffle .x1 .by3, .shuffle .x2 .by2, .shuffle .x3 .by1]

def doubleOps : List VecOp := quarterOps ++ diagonalOps ++ quarterOps ++ undoDiagonalOps

def roundStart : Nat := 0x35

def loopControl : Nat := 0x123

def roundCode : Option (List Instr) := do
  let code ← blockCode
  return (code.filter fun (offset, _) => roundStart ≤ offset && offset < loopControl).map Prod.snd

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem round_decoded : roundCode = some (doubleOps.flatMap VecOp.instructions) := by
  decide +kernel

def VecOp.update (bank : Xmms) : VecOp → Xmms
  | .add d s => bank.set d (vbinApply .addd (bank.get d) (bank.get s))
  | .xor d s => bank.set d (vbinApply .xor (bank.get d) (bank.get s))
  | .rotate d r =>
    let left := vshiftApply .sll .w32 (bank.get d) (shiftPair r).1.toNat
    let right := vshiftApply .srl .w32 (bank.get d) (shiftPair r).2.toNat
    (bank.set .x4 right).set d (vbinApply .or left right)
  | .shuffle d p => bank.set d (vshufApply .d (bank.get d) p.code)

def execute (code : List Instr) (s : Cpu) : Cpu := code.foldl (fun s i => step i s) s

def VecOp.allowed : VecOp → Prop
  | .rotate d _ => d ≠ .x4
  | _ => True

private def vectorWrite (cpu : Cpu) (d : XmmReg) (value : BitVec 128) (len : Nat) : Cpu :=
  (cpu.setXmm d value).setRip (cpu.rip + BitVec.ofNat 64 len)

@[simp] private theorem vectorWrite_stopped (cpu : Cpu) (d : XmmReg) (value : BitVec 128)
    (len : Nat) : (vectorWrite cpu d value len).stopped = cpu.stopped := rfl

@[simp] private theorem vectorWrite_xmm (cpu : Cpu) (d : XmmReg) (value : BitVec 128)
    (len : Nat) : (vectorWrite cpu d value len).xmm = cpu.xmm.set d value := rfl

private theorem step_move (cpu : Cpu) (d s : XmmReg) (h : cpu.stopped = false) :
    step ⟨.vmov .dqa d s, 4⟩ cpu = vectorWrite cpu d (cpu.getXmm s) 4 := by
  simp only [step, h, Bool.false_eq_true, if_false]
  rfl

private theorem step_add (cpu : Cpu) (d s : XmmReg) (h : cpu.stopped = false) :
    step ⟨.vbin .addd d s, 4⟩ cpu = vectorWrite cpu d (vbinApply .addd (cpu.getXmm d) (cpu.getXmm s)) 4 := by
  simp only [step, h, Bool.false_eq_true, if_false]
  simp (config := { decide := true }) [vectorWrite, Op.lockIllegal, vbinFlags, VBinKind.isMinMax]

private theorem step_xor (cpu : Cpu) (d s : XmmReg) (h : cpu.stopped = false) :
    step ⟨.vbin .xor d s, 4⟩ cpu = vectorWrite cpu d (vbinApply .xor (cpu.getXmm d) (cpu.getXmm s)) 4 := by
  simp only [step, h, Bool.false_eq_true, if_false]
  simp (config := { decide := true }) [vectorWrite, Op.lockIllegal, vbinFlags, VBinKind.isMinMax]

private theorem step_or (cpu : Cpu) (d s : XmmReg) (h : cpu.stopped = false) :
    step ⟨.vbin .or d s, 4⟩ cpu = vectorWrite cpu d (vbinApply .or (cpu.getXmm d) (cpu.getXmm s)) 4 := by
  simp only [step, h, Bool.false_eq_true, if_false]
  simp (config := { decide := true }) [vectorWrite, Op.lockIllegal, vbinFlags, VBinKind.isMinMax]

private theorem step_shift_left (cpu : Cpu) (d : XmmReg) (n : BitVec 8) (h : cpu.stopped = false) :
    step ⟨.vshifti .sll .w32 d n, 5⟩ cpu = vectorWrite cpu d (vshiftApply .sll .w32 (cpu.getXmm d) n.toNat) 5 := by
  simp only [step, h, Bool.false_eq_true, if_false]
  rfl

private theorem step_shift_right (cpu : Cpu) (d : XmmReg) (n : BitVec 8) (h : cpu.stopped = false) :
    step ⟨.vshifti .srl .w32 d n, 5⟩ cpu = vectorWrite cpu d (vshiftApply .srl .w32 (cpu.getXmm d) n.toNat) 5 := by
  simp only [step, h, Bool.false_eq_true, if_false]
  rfl

private theorem step_shuffle (cpu : Cpu) (d : XmmReg) (p : BitVec 8) (h : cpu.stopped = false) :
    step ⟨.vshuf .d d d p, 5⟩ cpu = vectorWrite cpu d (vshufApply .d (cpu.getXmm d) p) 5 := by
  simp only [step, h, Bool.false_eq_true, if_false]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem execute_vec (op : VecOp) (cpu : Cpu) (h : cpu.stopped = false)
    (admitted : op.allowed) :
    let result := execute op.instructions cpu
    result.xmm = op.update cpu.xmm ∧ result.stopped = false := by
  cases op with
  | add d s => simp [execute, VecOp.instructions, VecOp.update, step_add, Cpu.getXmm, h]
  | xor d s => simp [execute, VecOp.instructions, VecOp.update, step_xor, Cpu.getXmm, h]
  | shuffle d n => simp [execute, VecOp.instructions, VecOp.update, step_shuffle, Cpu.getXmm, h]
  | rotate d r =>
    have noAlias : d ≠ .x4 := admitted
    simp only [execute, VecOp.instructions, VecOp.update, List.foldl_cons, List.foldl_nil,
      step_move, step_shift_left, step_shift_right, step_or, h, vectorWrite_stopped,
      vectorWrite_xmm, Cpu.getXmm, Xmms.get_set_same, Xmms.get_set_ne _ d .x4 _ noAlias,
      Xmms.get_set_ne _ .x4 d _ (Ne.symm noAlias), and_true]
    cases d <;> simp_all [Xmms.set]

theorem execute_vectors (ops : List VecOp) (cpu : Cpu) (h : cpu.stopped = false)
    (admitted : ∀ op ∈ ops, op.allowed) :
    (execute (ops.flatMap VecOp.instructions) cpu).xmm = ops.foldl VecOp.update cpu.xmm := by
  induction ops generalizing cpu with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.flatMap_cons, execute, List.foldl_append, List.foldl_cons]
    have effect := execute_vec op cpu h (admitted op (by simp))
    have tail := ih (execute op.instructions cpu) effect.2 (fun inst mem => admitted inst (by simp [mem]))
    rw [effect.1.symm]
    exact tail

def vectorStable (cpu : Cpu) : Cpu := {cpu with xmm := {}, rip := 0#64}

def VecOp.bytes (op : VecOp) : Nat := (op.instructions.map Instr.len).sum

@[simp] private theorem vectorWrite_stable (cpu : Cpu) (d : XmmReg) (v : BitVec 128) (n : Nat) :
    vectorStable (vectorWrite cpu d v n) = vectorStable cpu := rfl

@[simp] private theorem vectorWrite_rip (cpu : Cpu) (d : XmmReg) (v : BitVec 128) (n : Nat) :
    (vectorWrite cpu d v n).rip = cpu.rip + BitVec.ofNat 64 n := rfl

private theorem vector_frame (op : VecOp) (cpu : Cpu) (h : cpu.stopped = false) :
    let out := execute op.instructions cpu
    vectorStable out = vectorStable cpu ∧ out.rip = cpu.rip + BitVec.ofNat 64 op.bytes ∧ out.stopped = false := by
  cases op with
  | add d s => simp [execute, VecOp.instructions, VecOp.bytes, step_add, h]
  | xor d s => simp [execute, VecOp.instructions, VecOp.bytes, step_xor, h]
  | shuffle d p => simp [execute, VecOp.instructions, VecOp.bytes, step_shuffle, h]
  | rotate d r =>
    simp only [execute, VecOp.instructions, VecOp.bytes, List.foldl_cons, List.foldl_nil,
      step_move, step_shift_left, step_shift_right, step_or, h, vectorWrite_stopped, vectorWrite_stable,
      vectorWrite_rip, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, BitVec.add_assoc]
    exact ⟨trivial, rfl, trivial⟩

theorem execute_vector_frame (ops : List VecOp) (cpu : Cpu) (h : cpu.stopped = false) :
    let out := execute (ops.flatMap VecOp.instructions) cpu
    vectorStable out = vectorStable cpu ∧
    out.rip = cpu.rip + BitVec.ofNat 64 ((ops.map VecOp.bytes).sum) ∧ out.stopped = false := by
  induction ops generalizing cpu with
  | nil => simp [execute, h]
  | cons op tail ih =>
    let next := execute op.instructions cpu
    have head := vector_frame op cpu h
    have rest := ih next head.2.2
    simp only [List.flatMap_cons, execute, List.foldl_append, List.map_cons, List.sum_cons,
      BitVec.ofNat_add, ← BitVec.add_assoc]
    exact ⟨rest.1.trans head.1, rest.2.1.trans (by rw [head.2.1]), rest.2.2⟩

def row (i : Slot) : XmmReg :=
  match i.val / 4 with
  | 0 => .x0
  | 1 => .x1
  | 2 => .x2
  | _ => .x3

def readWords (bank : Xmms) : State :=
  Vector.ofFn fun i => lane (bank.get (row i)) (Fin.ofNat 4 i.val)

private theorem quarter_computes (bank : Xmms) (i : Lane) :
    let result := quarterOps.foldl VecOp.update bank
    let (a, b, c, d) := quarterRound (lane (bank.get .x0) i) (lane (bank.get .x1) i)
      (lane (bank.get .x2) i) (lane (bank.get .x3) i)
    (lane (result.get .x0) i, lane (result.get .x1) i,
      lane (result.get .x2) i, lane (result.get .x3) i) = (a, b, c, d) := by
  simp (config := { decide := true }) only [quarterOps, List.foldl_cons, List.foldl_nil, VecOp.update,
    Xmms.get_set_same, Xmms.get_set_ne, lane_add, lane_xor, lane_rotate, quarterRound,
    Rotation.left, reduceCtorEq, not_false_eq_true]

private def column (bank : Xmms) (i : Lane) :=
  quarterRound (lane (bank.get .x0) i) (lane (bank.get .x1) i)
    (lane (bank.get .x2) i) (lane (bank.get .x3) i)

private theorem quarter_a (bank : Xmms) (i : Lane) :
    lane ((quarterOps.foldl VecOp.update bank).get .x0) i = (column bank i).1 :=
  congrArg Prod.fst (quarter_computes bank i)

private theorem quarter_b (bank : Xmms) (i : Lane) :
    lane ((quarterOps.foldl VecOp.update bank).get .x1) i = (column bank i).2.1 :=
  congrArg (fun p : UInt32 × UInt32 × UInt32 × UInt32 => p.2.1) (quarter_computes bank i)

private theorem quarter_c (bank : Xmms) (i : Lane) :
    lane ((quarterOps.foldl VecOp.update bank).get .x2) i = (column bank i).2.2.1 :=
  congrArg (fun p : UInt32 × UInt32 × UInt32 × UInt32 => p.2.2.1) (quarter_computes bank i)

private theorem quarter_d (bank : Xmms) (i : Lane) :
    lane ((quarterOps.foldl VecOp.update bank).get .x3) i = (column bank i).2.2.2 :=
  congrArg (fun p : UInt32 × UInt32 × UInt32 × UInt32 => p.2.2.2) (quarter_computes bank i)

private theorem quarter_state_at (s : State) (a b c d : Slot) (i : Nat) (hi : i < 16) :
    (quarterRoundState s a b c d)[i] =
      let q := quarterRound s[a] s[b] s[c] s[d]
      if d.val = i then q.2.2.2 else if c.val = i then q.2.2.1
      else if b.val = i then q.2.1 else if a.val = i then q.1 else s[i] := by
  cases result : quarterRound s[a] s[b] s[c] s[d] with
  | mk wa rest =>
    rcases rest with ⟨wb, wc, wd⟩
    simp only [quarterRoundState, result, Vector.getElem_set]

private theorem vectorAt (s : State) (i : Slot) : s[i] = s[i.val] := rfl

private def layerColumns (s : State) : State :=
  Vector.ofFn fun i =>
    let ln := i.val % 4
    let q := quarterRound s[ln] s[4 + ln] s[8 + ln] s[12 + ln]
    match i.val / 4 with
    | 0 => q.1
    | 1 => q.2.1
    | 2 => q.2.2.1
    | _ => q.2.2.2

private def rotateRows (inverse : Bool) (s : State) : State :=
  Vector.ofFn fun i =>
    let r := i.val / 4
    let amount := if inverse then 4 - r else r
    let col := (i.val % 4 + amount) % 4
    s[4 * r + col]'(by omega)

private theorem indices (i : Nat) (hi : i < 16) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega

attribute [local irreducible] lane quarterOps VecOp.update quarterRound

set_option maxHeartbeats 1500000 in
private theorem columns_simulated (bank : Xmms) :
    readWords (quarterOps.foldl VecOp.update bank) = layerColumns (readWords bank) := by
  apply Vector.ext
  intro i hi
  rcases indices i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [readWords, Vector.getElem_ofFn, row, layerColumns, Fin.val_mk, Nat.reduceDiv,
      Nat.reduceMod, Nat.reduceAdd, quarter_a, quarter_b, quarter_c, quarter_d, column] <;> rfl

set_option maxHeartbeats 1300000 in
private theorem diagonals_simulated (bank : Xmms) :
    readWords (diagonalOps.foldl VecOp.update bank) = rotateRows false (readWords bank) ∧
    readWords (undoDiagonalOps.foldl VecOp.update bank) = rotateRows true (readWords bank) := by
  constructor <;> apply Vector.ext <;> intro i hi <;>
    rcases indices i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [readWords, Vector.getElem_ofFn, row, rotateRows, Fin.val_mk,
      Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
      diagonalOps, undoDiagonalOps, List.foldl_cons, List.foldl_nil, VecOp.update,
      Xmms.get_set_same, Xmms.get_set_ne, lane_shuffle, Shuffle.index, Bool.false_eq_true,
      if_false, if_true] <;> rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
private theorem layers_match (s : State) :
    rotateRows true (layerColumns (rotateRows false (layerColumns s))) = doubleRound s := by
  apply Vector.ext
  intro i hi
  rcases indices i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { maxDischargeDepth := 1, decide := true }) only [layerColumns, rotateRows,
      Vector.getElem_ofFn, Fin.val_mk, Fin.val_zero, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd,
      Nat.reduceMul, Nat.reduceSub, Bool.false_eq_true, if_false, if_true, doubleRound, vectorAt, quarter_state_at] <;>
    rfl

private theorem double_computes (bank : Xmms) :
    readWords (doubleOps.foldl VecOp.update bank) = doubleRound (readWords bank) := by
  simp only [doubleOps, List.foldl_append]
  rw [(diagonals_simulated _).2, columns_simulated, (diagonals_simulated _).1,
    columns_simulated, layers_match]

private theorem doubleOps_allowed : ∀ op ∈ doubleOps, op.allowed := by
  intro op mem
  simp only [doubleOps, quarterOps, diagonalOps, undoDiagonalOps,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp [VecOp.allowed]

theorem round_computes (cpu : Cpu) (running : cpu.stopped = false) :
    (roundCode.map fun instr => readWords (execute instr cpu).xmm) =
      some (doubleRound (readWords cpu.xmm)) := by
  rw [round_decoded, Option.map_some, Option.some.injEq,
    execute_vectors doubleOps cpu running doubleOps_allowed, double_computes]

theorem round_frame (cpu : Cpu) (h : cpu.stopped = false) :
    let out := execute (doubleOps.flatMap VecOp.instructions) cpu
    vectorStable out = vectorStable cpu ∧ out.rip = cpu.rip + 238#64 ∧ out.stopped = false := by
  have amount : BitVec.ofNat 64 (doubleOps.map VecOp.bytes).sum = 238#64 := by decide +kernel
  simpa only [amount] using execute_vector_frame doubleOps cpu h

end Crypto.ChaCha20.X86_64
