import Proofs.KzgVerifyBlobKzgProofBatch.X86Loops
import Proofs.BlsG1Uncompress.X86Fragments

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 46000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants keep_fetch_image)
open Crypto.BlsG1Neg.X86_64 (replay_observes)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

def bytes (adx : Bool) := if adx then x86ADXInstructions else x86Instructions

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses local_memory_effect)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority wrapper_form)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded Replay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)

def checkFragmentIn (bytes : List (Array UInt8)) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
      decide (decodeAt decodeChunk bytes off = some i ∧ off + i.len ≤ byteLength bytes ∧ off < 2 ^ 64) &&
        (Crypto.Poly1305.X86_64.scalarShape i.op).isSome &&
        (tail.isEmpty || Crypto.X86_64.linear i) && checkFragmentIn bytes (off + i.len) tail

private theorem before_live (s : Cpu) (i : Instr) (active : (step i s).ms = none) : s.ms = none := by
  cases fault : s.ms with
  | none => rfl
  | some _ => simp [step, Cpu.stopped, fault] at active

private theorem earlier_live (code : List Instr) (s : Cpu) (after : (execute code s).ms = none) :
    s.ms = none := by
  induction code generalizing s with
  | nil => exact after
  | cons i tail ih => exact before_live s i (ih (step i s) after)

theorem wrapper_replay_image {bytes : List (Array UInt8)} {base : Val} {rights : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (check : checkFragmentIn bytes off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded bytes base s) (entry : CodeAuthority bytes base rights)
    (grants : DataGrants rights ops s) (done : (execute ops s).ms = none) :
    ∃ events, Replay decodeChunk bytes base rights s ops events (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil _⟩
  | cons i tail ih =>
    simp only [checkFragmentIn, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨parsed, size, fit⟩, supported⟩, linear⟩, rest⟩ := check
    have form := wrapper_form supported
    obtain ⟨⟨data, observed, allowed⟩, remaining⟩ := grants
    have access : PermittedAccesses rights s i data := by
      refine ⟨?_, allowed⟩
      rintro _ ⟨j, inside, rfl⟩
      change j < i.len at inside
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.code _ (by omega)
    have live := earlier_live (i :: tail) s done
    have fetch := fetch_loaded image pc fit parsed
    cases tail with
    | nil => exact ⟨_, .step live fetch form observed access (.nil _)⟩
    | cons op restOps =>
      have nextLive := earlier_live (op :: restOps) (step i s) done
      have nextPC := form.next_pc live nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have still := keep_fetch_image image entry form live observed access
      obtain ⟨_, later⟩ := ih rest nextPC still remaining done
      exact ⟨_, .step live fetch form observed access later⟩



namespace Loops
theorem checked (adx : Bool) (l : Loop) :
    checkFragmentIn (bytes adx) (x86Site l).offset (test l) = true ∧
    checkFragmentIn (bytes adx) (x86Site l).backOffset (back l) = true := by
  cases adx <;> cases l <;> decide +kernel

theorem execute_test (adx : Bool) (l : Loop) (base : Val) (s : Cpu) (rights : Authority)
    (pc : s.rip = base + BitVec.ofNat 64 (x86Site l).offset)
    (image : loaded (bytes adx) base s) (entry : CodeAuthority (bytes adx) base rights)
    (data : DataGrants rights (test l) s) (live : s.ms = none)
    (target : canonical (s.rip + (x86Site l).exitDelta) = true) :
    Replay decodeChunk (bytes adx) base rights s (test l) (rangeEvents (test l) s) (execute (test l) s) := by
  obtain ⟨log,run⟩ := wrapper_replay_image (checked adx l).1 pc image entry data
    (by rw [branch l s live target]; exact live)
  rw [replay_observes run] at run
  exact run

theorem execute_back (adx : Bool) (l : Loop) (base : Val) (s : Cpu) (rights : Authority)
    (pc : s.rip = base + BitVec.ofNat 64 (x86Site l).backOffset)
    (image : loaded (bytes adx) base s) (entry : CodeAuthority (bytes adx) base rights)
    (data : DataGrants rights (back l) s) (live : s.ms = none)
    (target : canonical (s.rip + (x86Site l).backDelta) = true) :
    Replay decodeChunk (bytes adx) base rights s (back l) (rangeEvents (back l) s) (execute (back l) s) := by
  obtain ⟨log,run⟩ := wrapper_replay_image (checked adx l).2 pc image entry data
    (by rw [advance l s live target,increased s live]; exact live)
  rw [replay_observes run] at run
  exact run

#print axioms checked
#print axioms execute_test
#print axioms execute_back
end Loops
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64
