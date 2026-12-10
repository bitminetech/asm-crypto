import Proofs.BlsG1Neg.X86ActualLinked
import Proofs.BlsG1Neg.X86CopyTrace

namespace Crypto.BlsG1Neg.X86Profiles

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses local_memory_effect)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded Replay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)

abbrev wrapperDecoder := Crypto.X25519.Add.X86_64.decodeChunk

def checkFragment (accelerated : Bool) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
      decide (decodeAt wrapperDecoder (Crypto.BlsG1Neg.X86Profiles.image accelerated) off = some i ∧ off + i.len ≤ byteLength (Crypto.BlsG1Neg.X86Profiles.image accelerated) ∧ off < 2 ^ 64) &&
        (Crypto.Poly1305.X86_64.scalarShape i.op).isSome &&
        (tail.isEmpty || Crypto.X86_64.linear i) && checkFragment accelerated (off + i.len) tail

abbrev DataGrants := Crypto.BlsG1Neg.X86_64.DataGrants

private theorem before_live (s : Cpu) (i : Instr) (active : (step i s).ms = none) : s.ms = none := by
  cases fault : s.ms with
  | none => rfl
  | some _ => simp [step, Cpu.stopped, fault] at active

private theorem earlier_live (code : List Instr) (s : Cpu) (after : (execute code s).ms = none) :
    s.ms = none := by
  induction code generalizing s with
  | nil => exact after
  | cons i tail ih => exact before_live s i (ih (step i s) after)

private theorem keep_fetch_image {accelerated : Bool} {s : Cpu} {i : Instr} {base : Val} {rights : Authority}
    {data : List DataAccess} (image : loaded (Crypto.BlsG1Neg.X86Profiles.image accelerated) base s)
    (code : CodeAuthority (Crypto.BlsG1Neg.X86Profiles.image accelerated) base rights) (form : LocalForm i)
    (live : s.ms = none) (reported : localAccesses s i = some data)
    (access : PermittedAccesses rights s i data) :
    loaded (Crypto.BlsG1Neg.X86Profiles.image accelerated) base (step i s) := by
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
theorem wrapper_replay {accelerated : Bool} {base : Val} {rights : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (check : checkFragment accelerated off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded (Crypto.BlsG1Neg.X86Profiles.image accelerated) base s) (entry : CodeAuthority (Crypto.BlsG1Neg.X86Profiles.image accelerated) base rights)
    (grants : DataGrants rights ops s) (done : (execute ops s).ms = none) :
    ∃ events, Replay wrapperDecoder (Crypto.BlsG1Neg.X86Profiles.image accelerated) base rights s ops events (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil _⟩
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at check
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

theorem prefix_checked (accelerated : Bool) : checkFragment accelerated 0 beforeCall = true := by cases accelerated <;> decide +kernel
theorem suffix_checked (accelerated : Bool) : checkFragment accelerated 291 afterCall = true := by cases accelerated <;> decide +kernel

end Crypto.BlsG1Neg.X86Profiles
