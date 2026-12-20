import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLoops
import Proofs.AES128CTR.RISCV64Fragments

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64

open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk DataGrants observations runDecoded)
open Crypto.Poly1305.RISCV64 (CodeGrants executableAt)
open Crypto.Keccak256 (CodeLoaded byteLength fetchBytes decodeSequence instructionAt DecodedBytes decodedBytes)
open Crypto.ARM64.Imported (address_delta read8_of_cell)

def decodeAt (off : Nat) : Option Op :=
  instructionAt (decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions) off

private def readCode (m : Crypto.RISCV64.Memory) (p : Addr) : UInt8 := UInt8.ofBitVec (m.read8 p)

def fetch (base : Addr) (s : CPU) : Option Op := do
  let op ← decodeAt (s.pc - base).toNat
  decodeChunk (fetchBytes (readCode s.mem) s.pc op.width)

structure CodeLoadedAt (base : Addr) (s : CPU) : Prop where
  bytes : CodeLoaded (readCode s.mem) base riscvInstructions
  readOnly : ∀ i < byteLength riscvInstructions,
    let p := s.mem.perm (base + BitVec.ofNat 64 i)
    (p.w && !p.x) = false

private theorem decoded_bytes {off : Nat} {op : Op} (decoded : decodeAt off = some op) :
    Nonempty (DecodedBytes decodeChunk Op.width riscvInstructions 0 off op) := by
  unfold decodeAt instructionAt at decoded
  obtain ⟨sites, scanned, found⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨entry, selected, exactOp⟩ := Option.bind_eq_some_iff.mp found
  have site : entry = (off, op) := Prod.ext (by simpa using List.find?_some selected) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some selected
  rw [site] at present
  exact decodedBytes scanned present

theorem fetch_loaded {base : Addr} {s : CPU} {off : Nat} {op : Op}
    (loaded : CodeLoadedAt base s) (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (decoded : decodeAt off = some op) : fetch base s = some op := by
  have relative : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change (decodeAt (s.pc - base).toNat).bind
    (fun op => decodeChunk (fetchBytes (readCode s.mem) s.pc op.width)) = _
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

def checkFragment : Nat → List Op → Bool
  | _, [] => true
  | off, op :: tail =>
    decide (decodeAt off = some op ∧ off % 2 = 0 ∧ off + op.width ≤ byteLength riscvInstructions ∧ off < 2 ^ 64) &&
      (tail.isEmpty || op.linear) && checkFragment (off + op.width) tail

inductive Replay (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Replay base s [] s
  | step {s t : CPU} {op : Op} {events : List (List Access)}
      (fetched : fetch base s = some op)
      (grants : (op.accesses s).all (Access.permitted s.mem) = true)
      (tail : Replay base (op.step s) events t) : Replay base s (op.accesses s :: events) t

theorem Replay.append {base : Addr} {s t u : CPU} {a b : List (List Access)}
    (front : Replay base s a t) (back : Replay base t b u) : Replay base s (a ++ b) u := by
  induction front with
  | nil => exact back
  | step fetched grants _ ih => exact .step fetched grants (ih back)

theorem CodeLoadedAt.after_step {base : Addr} {s : CPU} {op : Op}
    (loaded : CodeLoadedAt base s) (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    CodeLoadedAt base (op.step s) := by
  constructor
  · intro i inside
    have same := op.protected_cell s (base + BitVec.ofNat 64 i) allowed (loaded.readOnly i inside)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ same)).trans (loaded.bytes i inside)
  · intro i inside
    simpa only [op.permissions s] using loaded.readOnly i inside

private theorem code_after_step {base : Addr} {s : CPU} (entry : CodeGrants riscvInstructions base s) (op : Op) :
    CodeGrants riscvInstructions base (op.step s) := by
  have permissions := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x)
    base (byteLength riscvInstructions)
  exact ⟨entry.align, by simpa only [Arm64.Memory.canExec, permissions] using entry.executable⟩


theorem Replay.keeps_code {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay base s events t) (image : CodeLoadedAt base s)
    (entry : CodeGrants riscvInstructions base s) :
    CodeLoadedAt base t ∧ CodeGrants riscvInstructions base t := by
  induction run with
  | nil => exact ⟨image, entry⟩
  | @step s t op events fetched grants tail ih =>
    exact ih (image.after_step grants) (code_after_step entry op)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem fragment_replay {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment off ops = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s) (data : DataGrants ops s) :
    Replay base s (observations ops s) (runDecoded ops s) := by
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


#print axioms fetch_loaded
#print axioms Replay.append
#print axioms CodeLoadedAt.after_step
#print axioms Replay.keeps_code
#print axioms fragment_replay


set_option maxRecDepth 64000
set_option maxHeartbeats 36000000
namespace Loops

theorem checked (l : Loop) :
    checkFragment (rvSite l).offset ((test l).map Op.core) = true ∧
    checkFragment (rvSite l).backOffset ((back l).map Op.core) = true := by
  cases l <;> decide +kernel

theorem execute_test (l : Loop) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (rvSite l).offset)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (data : DataGrants ((test l).map Op.core) s) :
    Replay base s (Crypto.Poly1305.RISCV64.observations (test l) s)
      (Crypto.Poly1305.RISCV64.execute (test l) s) := by
  have run := fragment_replay (checked l).1 pc image entry data
  cases l <;> exact run

theorem execute_back (l : Loop) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (rvSite l).backOffset)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (data : DataGrants ((back l).map Op.core) s) :
    Replay base s (Crypto.Poly1305.RISCV64.observations (back l) s)
      (Crypto.Poly1305.RISCV64.execute (back l) s) := by
  have run := fragment_replay (checked l).2 pc image entry data
  cases l <;> exact run

#print axioms checked
#print axioms execute_test
#print axioms execute_back
end Loops
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64
