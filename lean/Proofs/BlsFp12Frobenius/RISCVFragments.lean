import Proofs.BlsFp12Frobenius.RISCVReplay

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (CodeGrants executableAt)
open Crypto.ARM64.Imported (read8_of_cell)

def Op.linear : Op → Bool
  | .ordinary op => op.linear
  | .unsignedHalfword .. => true

theorem Op.linear_pc (op : Op) (h : op.linear = true) (s : CPU) :
    (op.step s).pc = s.pc + BitVec.ofNat 64 op.width := by
  cases op with
  | ordinary op => exact op.linear_pc h s
  | unsignedHalfword _ _ _ => rfl

theorem linear_run (ops : List Op) (s : CPU) (ok : ops.all Op.linear = true) :
    (run ops s).pc = s.pc + BitVec.ofNat 64 (ops.map Op.width).sum := by
  induction ops generalizing s with
  | nil => simp [run]
  | cons op tail ih =>
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
    change (run tail (op.step s)).pc = s.pc + BitVec.ofNat 64 (op.width + (tail.map Op.width).sum)
    rw [ih _ b, op.linear_pc a, BitVec.ofNat_add, BitVec.add_assoc]

def observations : List Op → CPU → List (List Observation)
  | [], _ => []
  | op :: ops, s => op.accesses s :: observations ops (op.step s)

def DataGrants : List Op → CPU → Prop
  | [], _ => True
  | op :: ops, s => ((op.accesses s).drop 1).all (Observation.permitted s.mem) = true ∧ DataGrants ops (op.step s)

theorem grants_append (a b : List Op) (s : CPU) :
    DataGrants (a ++ b) s ↔ DataGrants a s ∧ DataGrants b (run a s) := by
  induction a generalizing s with
  | nil => simp [DataGrants, run]
  | cons op tail ih =>
    change ((_ ∧ DataGrants (tail ++ b) (op.step s)) ↔
      (_ ∧ DataGrants tail (op.step s)) ∧ DataGrants b (run tail (op.step s)))
    rw [ih, and_assoc]

theorem observe_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change op.accesses s :: observations (tail ++ b) (op.step s) = _
    rw [ih]
    rfl

theorem no_data (ops : List Op) (s : CPU) (pure : ∀ op ∈ ops, ∀ t : CPU, (op.accesses t).drop 1 = []) :
    DataGrants ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih =>
    refine ⟨?_, ih _ (fun i hi => pure i (List.mem_cons_of_mem _ hi))⟩
    rw [pure op List.mem_cons_self]
    rfl

def checkFragment (bytes : List (Array UInt8)) : Nat → List Op → Bool
  | _, [] => true
  | off, op :: tail =>
    decide (decodeAt bytes off = some op ∧ off % 2 = 0 ∧ off + op.width ≤ byteLength bytes ∧ off < 2 ^ 64) &&
      (tail.isEmpty || op.linear) && checkFragment bytes (off + op.width) tail

private theorem fetch_head (op : Op) (s : CPU) : op.accesses s = .native (.fetch s.pc op.width) :: (op.accesses s).drop 1 := by
  cases op with
  | unsignedHalfword _ _ _ => rfl
  | ordinary op =>
    have core : op.accesses s = .fetch s.pc op.width :: (op.accesses s).drop 1 := by
      cases op with
      | core op =>
        cases op with
        | core op =>
          cases op with
          | core op => cases op <;> rfl
          | addImmediateWord => rfl
        | mul | sltu => rfl
      | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => rfl
    change (op.accesses s).map Observation.native =
      .native (.fetch s.pc op.width) :: ((op.accesses s).map Observation.native).drop 1
    have drop (events : List Crypto.RISCV64.Access) : (events.map Observation.native).drop 1 =
        (events.drop 1).map Observation.native := by cases events <;> rfl
    rw [drop]
    exact congrArg (List.map Observation.native) core

private theorem take_step {bytes : List (Array UInt8)} {base : Addr} {s : CPU} {op : Op}
    (text : CodeGrants bytes base s) (image : Loaded bytes base s.mem)
    (grants : (op.accesses s).all (Observation.permitted s.mem) = true) :
    CodeGrants bytes base (op.step s) ∧ Loaded bytes base (op.step s).mem := by
  have keep := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x) base (byteLength bytes)
  refine ⟨⟨text.align, by simpa only [Arm64.Memory.canExec, keep] using text.executable⟩, ?_⟩
  intro i fits
  have enabled := (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp text.executable i fits
  have same := op.protected_cell s (base + BitVec.ofNat 64 i) grants (by simp [enabled])
  exact (congrArg UInt8.ofBitVec (read8_of_cell _ same)).trans (image i fits)

theorem fragment_replay {bytes : List (Array UInt8)} {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment bytes off ops = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (image : Loaded bytes base s.mem) (entry : CodeGrants bytes base s) (data : DataGrants ops s) :
    Replay bytes base s (observations ops s) (run ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil s
  | cons op tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨decoded, even, range, bound⟩, linear⟩, rest⟩ := checked
    have text := executableAt entry off op.width pc even range
    have grants : (op.accesses s).all (Observation.permitted s.mem) = true := by
      conv_lhs => rw [fetch_head op s]
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨text, data.1⟩
    have first := fetch_loaded image pc bound decoded
    cases tail with
    | nil => exact .step first grants (.nil _)
    | cons next back =>
      have moved := op.linear_pc (by simpa using linear) s
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
      obtain ⟨nextEntry, nextImage⟩ := take_step entry image grants
      exact .step first grants (ih rest moved nextImage nextEntry data.2)


theorem Replay.append {bytes : List (Array UInt8)} {base : Addr} {s mid out : CPU}
    {a b : List (List Observation)} (front : Replay bytes base s a mid) (back : Replay bytes base mid b out) :
    Replay bytes base s (a ++ b) out := by
  induction front with
  | nil => exact back
  | step fetch grant _ ih => exact .step fetch grant (ih back)

def leave := (Crypto.Poly1305.RISCV64.callerLeave 96).map (fun op => Op.ordinary (.core op))

set_option maxRecDepth 20000 in
theorem fragments_checked :
    checkFragment riscvInstructions 0 capture = true ∧
    checkFragment riscvInstructions 42 addresses = true ∧
    checkFragment riscvInstructions 68 copySetup = true ∧
    checkFragment riscvInstructions 74 copy = true ∧
    checkFragment riscvInstructions 92 readyNegate = true ∧
    checkFragment riscvInstructions 98 [callNegate] = true ∧
    checkFragment riscvInstructions 102 readyMultiply = true ∧
    checkFragment riscvInstructions 118 [callMultiply] = true ∧
    checkFragment riscvInstructions 122 count = true ∧
    checkFragment riscvInstructions 130 leave = true := by
  decide +kernel

end Crypto.BlsFp12Frobenius.RISCV64
