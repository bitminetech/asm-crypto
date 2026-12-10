import Proofs.BlsFpSqrt.RISCVStandardSquared

namespace Crypto.BlsFpSqrt.RISCV64.Standard
open Crypto.BlsFpSqrt.RISCV64 (scanStep repetitions compare_word compare_start compareStart scan_six chosen reject decide_words equalLimbs chosen_code)
abbrev riscvInstructions := Crypto.BlsFpSqrt.Standard.riscvInstructions

set_option maxRecDepth 16000
set_option maxHeartbeats 9500000

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.Poly1305.RISCV64 (Op Replay loaded CodeGrants DataGrants execute)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

open Crypto.BlsFpNeg.ARM64 (readWords)

theorem read_grant (m : Arm64.Memory) (r : Region) (valid : r.Valid)
    (aligned : r.base.toNat % 8 = 0) (allows : ∀ p, r.Contains p → m.canRead p 1 = true)
    (off : Nat) (multiple : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_read _ _ valid allows _ _ fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega


private def readable (m : Arm64.Memory) (p : Addr) (n : Nat) : Prop :=
  ∀ i < n, (Access.read (p + BitVec.ofNat 64 (8 * i)) .double).permitted m = true

private theorem scan_data (s : CPU)
    (left : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (right : (Access.read (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants scanStep s := by
  let first := Crypto.Poly1305.RISCV64.scalar (.load .double 6 29 0) 4
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · change ((Access.read (s.reg 29#5 + 0#64) .double).permitted s.mem && true) = true
    simpa only [BitVec.add_zero, Bool.and_true] using left
  · have result := right
    change ((Access.read ((first.step s).reg 30#5 + 0#64) .double).permitted
      (first.step s).mem && true) = true
    have keep : (first.step s).reg 30#5 = s.reg 30#5 := by
      simp (config := {decide := true}) [first, Op.step, Crypto.Poly1305.RISCV64.scalar,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step]
    have mem : (first.step s).mem = s.mem := rfl
    rw [keep, mem, BitVec.add_zero, Bool.and_true]
    exact result

private theorem scan_replay {base : Addr} (n : Nat) (s : CPU) (fits : n < 2 ^ 64)
    (count : s.reg 7#5 = BitVec.ofNat 64 n)
    (pc : s.pc = base + 68#64) (code : loaded riscvInstructions base s)
    (right : CodeGrants riscvInstructions base s) (leftReads : readable s.mem (s.reg 29#5) n)
    (rightReads : readable s.mem (s.reg 30#5) n) :
    ∃ events, Replay riscvInstructions base s (repetitions n) events (execute (repetitions n) s) := by
  induction n generalizing s with
  | zero => exact ⟨[], .nil _⟩
  | succ n ih =>
    have left0 := leftReads 0 (by omega)
    have right0 := rightReads 0 (by omega)
    simp only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at left0 right0
    obtain ⟨events, seen⟩ := wrapper_fragment spans_checked.2.2.2.1 pc code right (scan_data s left0 right0)
    let after := execute scanStep s
    by_cases last : n = 0
    · subst n
      refine ⟨events, ?_⟩
      change Replay riscvInstructions base s (scanStep ++ []) events (execute (scanStep ++ []) s)
      rwa [List.append_nil]
    · have outcome := compare_word s
      have countNext : after.reg 7#5 = BitVec.ofNat 64 n := by
        rw [outcome.count, count, BitVec.ofNat_add, BitVec.add_sub_cancel]
      have site : after.pc = base + 68#64 := by
        rw [outcome.pc, count, pc]
        have hs : BitVec.ofNat 64 (n + 1) ≠ 1#64 := by
          intro equal
          have nat := congrArg BitVec.toNat equal
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at nat
          change n + 1 = 1 at nat
          omega
        rw [if_neg hs]
      have keep := seen.keeps_code code right
      have nextLeft : readable after.mem (after.reg 29#5) n := by
        intro i hi
        rw [outcome.memory, outcome.left, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
          ← BitVec.ofNat_add]
        rw [show 8 + 8 * i = 8 * (i + 1) by omega]
        exact leftReads (i + 1) (by omega)
      have nextRight : readable after.mem (after.reg 30#5) n := by
        intro i hi
        rw [outcome.memory, outcome.right, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
          ← BitVec.ofNat_add]
        rw [show 8 + 8 * i = 8 * (i + 1) by omega]
        exact rightReads (i + 1) (by omega)
      obtain ⟨more, walked⟩ := ih after (by omega) countNext site keep.1 keep.2 nextLeft nextRight
      rw [repetitions, execute_append]
      exact ⟨events ++ more, seen.append walked⟩

def decisionProgram : List Op := compareHead ++ (repetitions 6 ++ [reject])

private theorem square_start (s : CPU) : (squareArea s).base = (candidateArea s).base + 48#64 := by
  change (frame s).base + 1056#64 = (frame s).base + 1008#64 + 48#64
  rw [BitVec.add_assoc]
  rfl

private theorem compare_left_grants {base : Addr} {c : Invocation base} {s t : CPU} (sq : Squared c s t) :
    readable (compareStart t).mem ((compareStart t).reg 29#5) 6 := by
  have began := compare_start t
  have squareStart := square_start c.cpu
  have aligned : (squareArea c.cpu).base.toNat % 8 = 0 := by
    rw [squareStart, candidate_address, BitVec.toNat_add, BitVec.toNat_sub]
    have active := c.stackAligned
    change (((2 ^ 64 - 208 + (c.cpu.reg 2#5).toNat) % 2 ^ 64 + 48) % 2 ^ 64) % 8 = 0
    omega
  intro i inRange
  rw [began.memory, began.left, sq.stack, ← squareStart]
  exact read_grant t.mem (squareArea c.cpu) (regionSlice_valid _ _ _ c.frame_valid (by change 1056 + 48 ≤ 1216; decide))
    aligned (fun p h => sq.read p 1 (c.stackRead p
      (regionSlice_inside _ _ _ c.frame_valid (by change 1056 + 48 ≤ 1216; decide) p h))) _
    (by omega) (by change 8 * i + 8 ≤ 48; omega)

private theorem compare_right_grants {base : Addr} {c : Invocation base} {s t : CPU} (sq : Squared c s t) :
    readable (compareStart t).mem ((compareStart t).reg 30#5) 6 := by
  have began := compare_start t
  intro i inRange
  rw [began.memory, began.right, sq.input]
  exact read_grant t.mem (inputArea c.cpu) c.input.extent c.input.aligned
    (fun p h => sq.read p 1 (c.inputRead p h)) _ (by omega) (by change 8 * i + 8 ≤ 48; omega)

private theorem compare_head_replays {base : Addr} {t : CPU} (pc : t.pc = base + 58#64)
    (code : loaded riscvInstructions base t) (rights : CodeGrants riscvInstructions base t) :
    ∃ events, Replay riscvInstructions base t compareHead events (compareStart t) :=
  wrapper_fragment (off := 58) spans_checked.2.2.1 pc code rights ⟨rfl, rfl, rfl, rfl, trivial⟩

private theorem compare_head_pc {base : Addr} {t : CPU} (pc : t.pc = base + 58#64) :
    (compareStart t).pc = base + 68#64 := by
  rw [(compare_start t).pc, pc, BitVec.add_assoc]
  rfl

private theorem scan_branch_pc {base : Addr} {t : CPU} (count : t.reg 7#5 = 6#64)
    (pc : t.pc = base + 68#64) : (execute (repetitions 6) t).pc = base + 94#64 := by
  rw [(scan_six t count).pc, pc, BitVec.add_assoc]
  rfl

private theorem reject_replays {base : Addr} {t : CPU} (pc : t.pc = base + 94#64)
    (code : loaded riscvInstructions base t) (rights : CodeGrants riscvInstructions base t) :
    ∃ events, Replay riscvInstructions base t [reject] events (reject.step t) :=
  wrapper_fragment (off := 94) spans_checked.2.2.2.2.1 pc code rights ⟨rfl, trivial⟩

private theorem join_decision {base : Addr} {t : CPU} {front scan after : List (List Access)}
    (head : Replay riscvInstructions base t compareHead front (compareStart t))
    (body : Replay riscvInstructions base (compareStart t) (repetitions 6) scan
      (execute (repetitions 6) (compareStart t)))
    (route : Replay riscvInstructions base (execute (repetitions 6) (compareStart t)) [reject] after
      (reject.step (execute (repetitions 6) (compareStart t)))) :
    Replay riscvInstructions base t decisionProgram (front ++ (scan ++ after)) (chosen t) :=
  head.append (body.append route)

theorem decision_replay {base : Addr} {c : Invocation base} {s t : CPU} (sq : Squared c s t)
    (code : loaded riscvInstructions base t) (rights : CodeGrants riscvInstructions base t) :
    ∃ events, Replay riscvInstructions base t decisionProgram events (chosen t) := by
  obtain ⟨front, head⟩ := compare_head_replays sq.pc code rights
  obtain ⟨scopedCode, scopedRights⟩ := head.keeps_code code rights
  have count : (compareStart t).reg 7#5 = 6#64 := (compare_start t).count
  have pc := compare_head_pc sq.pc
  obtain ⟨events, scan⟩ := scan_replay 6 (compareStart t) (by decide)
    count pc scopedCode scopedRights (compare_left_grants sq) (compare_right_grants sq)
  obtain ⟨keptCode, keptRights⟩ := scan.keeps_code scopedCode scopedRights
  obtain ⟨after, route⟩ := reject_replays (scan_branch_pc count pc) keptCode keptRights
  exact ⟨front ++ (events ++ after), join_decision head scan route⟩

theorem decision_value {base : Addr} {c : Invocation base} {s t : CPU} (sq : Squared c s t) :
    equalLimbs t = accepted c.cpu := by
  have squareStart : (candidateArea c.cpu).base + 48#64 = (squareArea c.cpu).base := by
    change (frame c.cpu).base + 1008#64 + 48#64 = (frame c.cpu).base + 1056#64
    rw [BitVec.add_assoc]
    rfl
  have same : ReadSame t.mem c.cpu.mem (inputArea c.cpu) :=
    fun p h => sq.frame p (fun owns => c.stackInput p ⟨owns, h⟩)
  unfold equalLimbs accepted
  rw [sq.stack, squareStart, sq.input]
  change ((readLimbs t.mem (squareArea c.cpu).base).value ==
      (readLimbs t.mem (inputArea c.cpu).base).value) = _
  rw [sq.value, same.limbs c.input.extent (by change 48 ≤ 48; decide), ← inputValue,
    reference_of_candidate _ c.inputReduced]
  change (squareValue c.cpu == inputValue c.cpu) =
    (if squareValue c.cpu = inputValue c.cpu then some (candidateValue c.cpu) else none).isSome
  by_cases matchValue : squareValue c.cpu = inputValue c.cpu <;> simp [matchValue]

end Crypto.BlsFpSqrt.RISCV64.Standard
