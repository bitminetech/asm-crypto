import Proofs.BlsG1Uncompress.X86StandardLayout
import Proofs.BlsG1Neg.X86Linked
import Proofs.BlsG1Neg.X86CopyTrace

namespace Crypto.BlsG1Uncompress.X86_64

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

abbrev checkFragment := checkFragmentIn x86Instructions

def DataGrants (rights : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: tail, s =>
    (∃ data, localAccesses s i = some data ∧
      ∀ a ∈ data, ∀ p, DataByte a p → canonical p = true ∧
        (if a.write then rights.writable p else rights.readable p)) ∧
      DataGrants rights tail (step i s)

private theorem before_live (s : Cpu) (i : Instr) (active : (step i s).ms = none) : s.ms = none := by
  cases fault : s.ms with
  | none => rfl
  | some _ => simp [step, Cpu.stopped, fault] at active

private theorem earlier_live (code : List Instr) (s : Cpu) (after : (execute code s).ms = none) :
    s.ms = none := by
  induction code generalizing s with
  | nil => exact after
  | cons i tail ih => exact before_live s i (ih (step i s) after)

theorem keep_fetch_image {bytes : List (Array UInt8)} {s : Cpu} {i : Instr} {base : Val} {rights : Authority}
    {data : List DataAccess} (image : loaded bytes base s)
    (code : CodeAuthority bytes base rights) (form : LocalForm i)
    (live : s.ms = none) (reported : localAccesses s i = some data)
    (access : PermittedAccesses rights s i data) :
    loaded bytes base (step i s) := by
  obtain ⟨effect, touched, memory, _⟩ := local_memory_effect i s s.mem data form live reported (fun _ _ => rfl)
  intro j inside
  let p := base + BitVec.ofNat 64 j
  have outside : ¬effect.touches p := by
    intro hit
    obtain ⟨a, recorded, writes, stored⟩ := touched p hit
    have allowed := (access.2 a recorded p stored).2
    exact code.separate p (code.code j inside).2 (by simpa [writes] using allowed)
  change UInt8.ofBitVec ((step i s).mem.read p) = _
  rw [memory, effect.frame _ _ outside]
  exact image j inside

set_option maxRecDepth 8192 in
theorem wrapper_observations_length (ops : List Instr) (s : Cpu) :
    (Crypto.BlsG1Neg.X86_64.observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [Crypto.BlsG1Neg.X86_64.observations, List.length_cons, ih]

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


theorem wrapper_replay {base : Val} {rights : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (check : checkFragment off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded x86Instructions base s) (entry : CodeAuthority x86Instructions base rights)
    (grants : DataGrants rights ops s) (done : (execute ops s).ms = none) :
    ∃ events, Replay decodeChunk x86Instructions base rights s ops events (execute ops s) :=
  wrapper_replay_image check pc image entry grants done

theorem replay_preserves_image {base : Val} {rights : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Crypto.X86_64.Event}
    (run : Replay decodeChunk x86Instructions base rights s ops events t)
    (image : loaded x86Instructions base s) (entry : CodeAuthority x86Instructions base rights) :
    loaded x86Instructions base t := by
  induction run with
  | nil => exact image
  | step live _ form observed access _ ih =>
    exact ih (keep_fetch_image image entry form live observed access)

end Crypto.BlsG1Uncompress.X86_64
