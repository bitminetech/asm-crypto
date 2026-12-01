import Proofs.Poly1305.RISCV64Replay

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.Keccak256 (byteLength)

structure CodeGrants (bytes : List (Array UInt8)) (base : Addr) (s : CPU) : Prop where
  align : base.toNat % 2 = 0
  executable : s.mem.canExec base (byteLength bytes) = true

def checkFragment (bytes : List (Array UInt8)) : Nat → List Op → Bool
  | _, [] => true
  | off, op :: tail =>
    decide (decodeAt bytes off = some op ∧ off % 2 = 0 ∧ off + op.width ≤ byteLength bytes ∧ off < 2 ^ 64) &&
      (tail.isEmpty || op.linear) && checkFragment bytes (off + op.width) tail

def DataGrants : List Op → CPU → Prop
  | [], _ => True
  | op :: rest, s =>
    ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧ DataGrants rest (op.step s)

theorem dataGrants_append (one other : List Op) (s : CPU) :
    DataGrants (one ++ other) s ↔ DataGrants one s ∧ DataGrants other (execute one s) := by
  induction one generalizing s with
  | nil => simp [DataGrants, execute]
  | cons op tail ih =>
    simp only [List.cons_append, DataGrants, ih, execute, List.foldl_cons, and_assoc]

private theorem fetch_head (op : Op) (s : CPU) :
    op.accesses s = .fetch s.pc op.width :: (op.accesses s).drop 1 := by
  cases op with
  | core ext =>
    cases ext with
    | core instruction => cases instruction <;> rfl
    | addImmediateWord => rfl
  | mul | sltu => rfl

theorem CodeGrants.keep {bytes : List (Array UInt8)} {base : Addr} {s : CPU} (entry : CodeGrants bytes base s) (op : Op) :
    CodeGrants bytes base (op.step s) := by
  have permissions := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x) base (byteLength bytes)
  exact ⟨entry.align, by simpa only [Arm64.Memory.canExec, permissions] using entry.executable⟩

theorem executableAt {bytes : List (Array UInt8)} {base : Addr} {s : CPU}
    (entry : CodeGrants bytes base s) (off width : Nat) (pc : s.pc = base + BitVec.ofNat 64 off)
    (even : off % 2 = 0) (fit : off + width ≤ byteLength bytes) :
    (Access.fetch s.pc width).permitted s.mem = true := by
  simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  · have aligned := entry.align
    rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro j hj
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp entry.executable _ (by omega)

theorem loaded_after_instruction {bytes : List (Array UInt8)} {base : Addr} {s : CPU} {op : Op}
    (code : loaded bytes base s) (entry : CodeGrants bytes base s)
    (grants : (op.accesses s).all (Access.permitted s.mem) = true) : loaded bytes base (op.step s) := by
  intro j hj
  have exec := (allPerm_true_iff _ _ _ _).mp entry.executable j hj
  have noWrite : ((s.mem.perm (base + BitVec.ofNat 64 j)).w && !(s.mem.perm (base + BitVec.ofNat 64 j)).x) = false := by
    simp [exec]
  change UInt8.ofBitVec ((op.step s).mem.read8 (base + BitVec.ofNat 64 j)) = _
  rw [read8_of_cell _ (op.protected_cell s _ grants noWrite)]
  exact code j hj

theorem fragment_replay {bytes : List (Array UInt8)} {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment bytes off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (code : loaded bytes base s)
    (entry : CodeGrants bytes base s) (data : DataGrants ops s) :
    ∃ events, Replay bytes base s ops events (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil s⟩
  | cons op tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨parsed, even, fits, bound⟩, linear⟩, rest⟩ := checked
    have read := executableAt entry off op.width pc even fits
    have grants : (op.accesses s).all (Access.permitted s.mem) = true := by
      conv_lhs => rw [fetch_head op s]
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨read, data.1⟩
    have first := fetch_loaded code pc bound parsed
    cases tail with
    | nil => exact ⟨_, .step first grants (.nil _)⟩
    | cons next back =>
      have moved := op.linear_pc (by simpa using linear) s
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
      obtain ⟨events, after⟩ := ih rest moved (loaded_after_instruction code entry grants) (entry.keep op) data.2
      exact ⟨_, .step first grants after⟩

theorem Replay.append {bytes : List (Array UInt8)} {base : Addr} {s t out : CPU} {left right : List Op}
    {first last : List (List Access)} (one : Replay bytes base s left first t) (other : Replay bytes base t right last out) :
    Replay bytes base s (left ++ right) (first ++ last) out := by
  induction one with
  | nil => exact other
  | step fetched granted _ ih => exact .step fetched granted (ih other)

theorem Replay.keeps_code {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Op} {events : List (List Access)} (run : Replay bytes base s ops events t)
    (code : loaded bytes base s) (entry : CodeGrants bytes base s) :
    loaded bytes base t ∧ CodeGrants bytes base t := by
  induction run with
  | nil => exact ⟨code, entry⟩
  | @step s t o tail events _ granted _ ih => exact ih (loaded_after_instruction code entry granted) (entry.keep o)

end Crypto.Poly1305.RISCV64
