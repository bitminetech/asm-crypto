import Proofs.KzgBatchImages.RISCVCellCalls

set_option autoImplicit false
set_option maxRecDepth 60000
namespace Crypto.Kzg.BatchImages.CellRoutine.RISCV64.Placed
open Calls (locate fetchAt readCode)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk DataGrants observations runDecoded)
open Crypto.Poly1305.RISCV64 (CodeGrants executableAt)
open Crypto.Keccak256 (CodeLoaded byteLength fetchBytes decodeSequence instructionAt DecodedBytes decodedBytes)
open Crypto.ARM64.Imported (address_delta read8_of_cell)


inductive Path (p : CellRoutine) (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Path p base s [] s
  | step {s t : CPU} {op : Op} {events : List (List Access)}
      (fetched : fetchAt p base s = some op)
      (grants : (op.accesses s).all (Access.permitted s.mem) = true)
      (tail : Path p base (op.step s) events t) : Path p base s (op.accesses s :: events) t

theorem Path.append {p : CellRoutine} {base : Addr} {a b c : CPU} {xs ys : List (List Access)}
    (first : Path p base a xs b) (last : Path p base b ys c) : Path p base a (xs++ys) c := by
  induction first with
  | nil => exact last
  | step fetch grant _ ih => exact .step fetch grant (ih last)

variable {p : CellRoutine}
structure Installed (p : CellRoutine) (base : Addr) (s : CPU) : Prop where
  bytes : CodeLoaded (readCode s) base (Calls.bytes p)
  readOnly : ∀ i < byteLength (Calls.bytes p),
    let p := s.mem.perm (base + BitVec.ofNat 64 i)
    (p.w && !p.x) = false

private theorem decoded_bytes {off : Nat} {op : Op} (decoded : locate p off = some op) :
    Nonempty (DecodedBytes decodeChunk Op.width (Calls.bytes p) 0 off op) := by
  unfold locate instructionAt at decoded
  obtain ⟨sites, scanned, found⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨entry, selected, exactOp⟩ := Option.bind_eq_some_iff.mp found
  have site : entry = (off, op) := Prod.ext (by simpa using List.find?_some selected) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some selected
  rw [site] at present
  exact decodedBytes scanned present

theorem fetch_loaded {base : Addr} {s : CPU} {off : Nat} {op : Op}
    (loaded : Installed p base s) (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (decoded : locate p off = some op) : fetchAt p base s = some op := by
  have relative : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change (locate p (s.pc - base).toNat).bind
    (fun op => decodeChunk (fetchBytes (readCode s) s.pc op.width)) = _
  rw [relative, decoded, Option.bind_some, pc]
  obtain ⟨site⟩ := decoded_bytes decoded
  exact site.fetch_code loaded.bytes

private theorem fetch_head (op : Op) (s : CPU) :
    op.accesses s = .fetch s.pc op.width :: (op.accesses s).drop 1 := by
  cases op with
  | core op =>
    cases op with
    | core op =>
      cases op with
      | core op => cases op <;> rfl
      | addImmediateWord => rfl
    | mul | sltu => rfl
  | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => rfl

def checkFragment (p : CellRoutine) : Nat → List Op → Bool
  | _, [] => true
  | off, op :: tail =>
    decide (locate p off = some op ∧ off % 2 = 0 ∧ off + op.width ≤ byteLength (Calls.bytes p) ∧ off < 2 ^ 64) &&
      (tail.isEmpty || op.linear) && checkFragment p (off + op.width) tail

theorem Installed.after_step {base : Addr} {s : CPU} {op : Op}
    (loaded : Installed p base s) (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    Installed p base (op.step s) := by
  constructor
  · intro i inside
    have same := op.protected_cell s (base + BitVec.ofNat 64 i) allowed (loaded.readOnly i inside)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ same)).trans (loaded.bytes i inside)
  · intro i inside
    simpa only [op.permissions s] using loaded.readOnly i inside

private theorem code_after_step {base : Addr} {s : CPU} (entry : CodeGrants (Calls.bytes p) base s) (op : Op) :
    CodeGrants (Calls.bytes p) base (op.step s) := by
  have permissions := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x)
    base (byteLength (Calls.bytes p))
  exact ⟨entry.align, by simpa only [Arm64.Memory.canExec, permissions] using entry.executable⟩


theorem keeps_code {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Path p base s events t) (image : Installed p base s)
    (entry : CodeGrants (Calls.bytes p) base s) :
    Installed p base t ∧ CodeGrants (Calls.bytes p) base t := by
  induction run with
  | nil => exact ⟨image, entry⟩
  | @step s t op events fetched grants tail ih =>
    exact ih (image.after_step grants) (code_after_step entry op)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem fragment_replay {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment p off ops = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (image : Installed p base s) (entry : CodeGrants (Calls.bytes p) base s) (data : DataGrants ops s) :
    Path p base s (observations ops s) (runDecoded ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil s
  | cons op tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨decoded, even, range, bound⟩, linear⟩, rest⟩ := checked
    have fetchGrant := executableAt entry off op.width pc even range
    have grants : (op.accesses s).all (Access.permitted s.mem) = true := by
      conv_lhs => rw [fetch_head op s]
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨fetchGrant, data.1⟩
    have fetched := fetch_loaded image pc bound decoded
    cases tail with
    | nil => exact .step fetched grants (.nil _)
    | cons next back =>
      have moved := op.linear_pc (by simpa using linear) s
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
      exact .step fetched grants (ih rest moved (image.after_step grants) (code_after_step entry op) data.2)



#print axioms keeps_code
#print axioms fragment_replay
end Crypto.Kzg.BatchImages.CellRoutine.RISCV64.Placed
