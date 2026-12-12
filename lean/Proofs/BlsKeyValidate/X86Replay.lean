import Proofs.BlsKeyValidate.X86Image
import Proofs.BlsG1Uncompress.X86Fragments
import Proofs.BlsG1Neg.X86Linked
import Proofs.BlsG1Neg.X86CopyTrace

set_option maxRecDepth 20000

namespace Crypto.BlsKeyValidate.X86_64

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

open BlsG1Uncompress.X86_64 (DataGrants keep_fetch_image)

private theorem before_live (s : Cpu) (i : Instr) (active : (step i s).ms = none) : s.ms = none := by
  cases fault : s.ms with
  | none => rfl
  | some _ => simp [step, Cpu.stopped, fault] at active

private theorem earlier_live (code : List Instr) (s : Cpu) (after : (execute code s).ms = none) :
    s.ms = none := by
  induction code generalizing s with
  | nil => exact after
  | cons i tail ih => exact before_live s i (ih (step i s) after)

theorem wrapper_replay {bytes : List (Array UInt8)} {base : Val} {rights : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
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



theorem checked_supported {bytes : List (Array UInt8)} {off : Nat} {ops : List Instr} (check : checkFragmentIn bytes off ops = true) : ∀ i ∈ ops, ∀ s,
    (Crypto.BlsFpNeg.X86_64.localAccesses s i).isSome = true := by
  induction ops generalizing off with
  | nil => simp
  | cons head tail ih =>
    simp only [checkFragmentIn, Bool.and_eq_true] at check
    intro i there s
    rcases List.mem_cons.mp there with rfl | later
    · have shape := Crypto.BlsG1Neg.X86_64.wrapper_form check.1.1.2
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

open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)

theorem wrapper_link {adx : Bool} {base : Val} {rights : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event}
    (path : Replay decodeChunk (bytes adx) base rights s ops events t) :
    LinkedReplay (family adx base) rights s events t := by
  refine (show LinkedReplay (wrapperFamily adx base) rights s events t from ?_).sumLeft _
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step (family := wrapperFamily adx base) (r := ()) live fetched
      (.inl (.localInstruction form)) (wrapper_observe_some observed) grants ih

theorem wrapper_step {adx : Bool} {base : Val} {rights : Authority} {s : Cpu}
    {off : Nat} {i : Instr} {data : List DataAccess}
    (decode : decodeAt decodeChunk (bytes adx) off = some i) (fits : off < 2^64)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded (bytes adx) base s)
    (form : BlsG1Uncompress.X86_64.WrapperForm () i) (live : s.ms = none)
    (seen : localAccesses s i = some data) (access : PermittedAccesses rights s i data) :
    LinkedReplay (family adx base) rights s [(s.rip, i, data)] (step i s) :=
  (LinkedReplay.step (family := wrapperFamily adx base) (r := ()) live
    (fetch_loaded image pc fits decode) (.inl form) (wrapper_observe_some seen) access (.nil _)).sumLeft _

end Crypto.BlsKeyValidate.X86_64
