import Proofs.KzgVerifyBlobKzgProof.X86Capture
import Proofs.BlsG1Uncompress.X86WrapperFamily
import Proofs.BlsG1Uncompress.X86HalfwordReplay

import Proofs.BlsG1Uncompress.X86Fragments

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay Family)
open Crypto.X86_64.FieldReplay (Replay loaded decodeAt fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsG1Uncompress.X86_64 (wrapperFamily)

abbrev bytes := instructions

def profileWrapperFamily (fast : Bool) (base : Val) : Family Unit :=
  { wrapperFamily base with bytes := fun _ => bytes fast, decoder := fun _ => decodeChunk }

theorem profile_wrapper_linked {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event}
    (path : Replay decodeChunk (bytes fast) base rights s ops events t) :
    LinkedReplay (profileWrapperFamily fast base) rights s events t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step (family := profileWrapperFamily fast base) (r := ()) live fetched (.localInstruction form) observed grants ih

open Crypto.BlsG1Uncompress.X86_64 (DataGrants keep_fetch_image)
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses local_memory_effect)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority wrapper_form)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded Replay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)

def accepted (i : Instr) : Bool :=
  decide (i = ⟨.shift .shl .q (.reg .rax) (.imm8 13),4⟩) ||
    (Crypto.Poly1305.X86_64.scalarShape i.op).isSome

theorem accepted_form {i : Instr} (ok : accepted i = true) : LocalForm i := by
  rcases Bool.or_eq_true_iff.mp ok with shift | standard
  · obtain rfl := of_decide_eq_true shift
    exact .scalar ⟨.shl .q (.reg .rax) 13, rfl⟩
  exact wrapper_form standard

def checkFragmentIn (bytes : List (Array UInt8)) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
      decide (decodeAt decodeChunk bytes off = some i ∧ off + i.len ≤ byteLength bytes ∧ off < 2 ^ 64) &&
        accepted i &&
        (tail.isEmpty || Crypto.X86_64.linear i) && checkFragmentIn bytes (off + i.len) tail

abbrev checkFragment (fast : Bool) := checkFragmentIn (bytes fast)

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
    have form := accepted_form supported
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

theorem checked_supported {adx : Bool} {off : Nat} {ops : List Instr} (check : checkFragment adx off ops = true) : ∀ i ∈ ops, ∀ s,
    (Crypto.BlsFpNeg.X86_64.localAccesses s i).isSome = true := by
  induction ops generalizing off with
  | nil => simp
  | cons head tail ih =>
    simp only [checkFragment, checkFragmentIn, Bool.and_eq_true] at check
    intro i there s
    rcases List.mem_cons.mp there with rfl | later
    · have shape := accepted_form check.1.1.2
      cases shape with
      | scalar supported =>
        obtain ⟨form, same⟩ := supported
        rcases i with ⟨op, width⟩
        change op = form.op at same
        subst op
        cases form
        case count => rename_i increment width operand; cases increment <;> rfl
        all_goals rfl
      | negate same => subst i; rfl
    · exact ih check.2 i later s

theorem capture_checked (fast : Bool) : checkFragment fast 0 entryCode = true := by
  cases fast <;> decide +kernel

#print axioms profile_wrapper_linked
#print axioms accepted_form
#print axioms wrapper_replay_image
#print axioms checked_supported
#print axioms capture_checked

end Crypto.Kzg.VerifyBlobKzgProof.X86_64
