import Proofs.Secp256k1LiftX.X86Entry
import Proofs.P256PointLoad.X86CoordinatePath
import Proofs.P256PointLoad.OtherCoordinateStores
import Proofs.KzgFrFromBytes.X86Linked

namespace Crypto.Secp256k1.LiftX.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants execute_live_before)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses local_memory_effect)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape wrapper_form)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded Replay)

abbrev frameImage := LiftXImage.X86_64.instructions

def checkPath : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt decodeChunk frameImage off = some i ∧ off + i.len ≤ byteLength frameImage ∧ off < 2 ^ 64) &&
      (wrapperShape i.op).isSome && (tail.isEmpty || Crypto.X86_64.linear i) && checkPath (off + i.len) tail

theorem scalar_access {s : Cpu} {i : Instr} (shape : (wrapperShape i.op).isSome = true) :
    localAccesses s i = Crypto.Poly1305.X86_64.localAccesses s i := by
  obtain ⟨op, width⟩ := i
  obtain ⟨⟨form, same⟩, _⟩ := Option.isSome_iff_exists.mp shape
  change op = form.op at same
  subst op
  cases form <;> try rfl
  case count =>
    simp only [Crypto.X86_64.ScalarForm.op]
    split <;> rfl

private theorem keep_image {base : Val} {rights : Authority} {s : Cpu} {i : Instr} {data : List DataAccess}
    (image : loaded frameImage base s) (code : CodeAuthority frameImage base rights) (form : LocalForm i)
    (live : s.ms = none) (observed : localAccesses s i = some data) (access : PermittedAccesses rights s i data) :
    loaded frameImage base (step i s) := by
  obtain ⟨effect, touched, memory, _⟩ := local_memory_effect i s s.mem data form live observed (fun _ _ => rfl)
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

theorem path_replay {base : Val} {rights : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (check : checkPath off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded frameImage base s) (entry : CodeAuthority frameImage base rights)
    (grants : DataGrants rights ops s) (done : (execute ops s).ms = none) :
    ∃ events, Replay decodeChunk frameImage base rights s ops events (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil _⟩
  | cons i tail ih =>
    simp only [checkPath, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨parsed, size, fit⟩, supported⟩, linear⟩, rest⟩ := check
    have form := wrapper_form supported
    obtain ⟨⟨data, observed, allowed⟩, remaining⟩ := grants
    have observedHere := (scalar_access supported).trans observed
    have access : PermittedAccesses rights s i data := by
      refine ⟨?_, allowed⟩
      rintro _ ⟨j, inside, rfl⟩
      change j < i.len at inside
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.code _ (by omega)
    have live := execute_live_before (i :: tail) s done
    have fetch := fetch_loaded image pc fit parsed
    cases tail with
    | nil => exact ⟨_, .step live fetch form observedHere access (.nil _)⟩
    | cons op restOps =>
      have nextLive := execute_live_before (op :: restOps) (step i s) done
      have nextPC := form.next_pc live nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have still := keep_image image entry form live observedHere access
      obtain ⟨_, later⟩ := ih rest nextPC still remaining done
      exact ⟨_, .step live fetch form observedHere access later⟩

open Crypto.P256.PointLoad.X86_64 (rangeCheck CheckedCoordinate read_and_check storeCoordinate)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def checkX := rangeCheck 1 443#64

theorem prologue_checked : checkPath 0 (enter ++ setup ++ testTag) = true := by decide +kernel
theorem epilogue_checked : checkPath 563 leave = true := by decide +kernel
theorem coordinate_checked : checkPath 54 checkX = true := by decide +kernel
theorem store_checked : checkPath 120 (storeCoordinate 0 4) = true := by decide +kernel

theorem coordinate_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 509#64) = true) :
    CheckedCoordinate 1 443#64 s (execute checkX s) := by
  exact read_and_check s 1 443#64 live (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using target)

end Crypto.Secp256k1.LiftX.X86_64
