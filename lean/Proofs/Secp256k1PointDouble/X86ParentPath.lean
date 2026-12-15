import Proofs.Secp256k1PointDouble.X86CallEntry
import Proofs.P256PointLoad.X86Paths

namespace Crypto.Secp256k1.PointDouble.X86_64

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

open Crypto.P256.PointLoad.X86_64 (decodeChunk scalar_access)

abbrev image := PointDoubleImage.X86_64.instructions

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

def checkPath : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt decodeChunk image off = some i ∧ off + i.len ≤ byteLength image ∧ off < 2 ^ 64) &&
      (wrapperShape i.op).isSome && (tail.isEmpty || Crypto.X86_64.linear i) && checkPath (off + i.len) tail

private theorem keep_image {base : Val} {rights : Authority} {s : Cpu} {i : Instr} {data : List DataAccess}
    (byteImage : loaded image base s) (code : CodeAuthority image base rights) (form : LocalForm i)
    (live : s.ms = none) (observed : localAccesses s i = some data) (access : PermittedAccesses rights s i data) :
    loaded image base (step i s) := by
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
  exact byteImage j inside

theorem path_replay {base : Val} {rights : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (check : checkPath off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (byteImage : loaded image base s) (entry : CodeAuthority image base rights)
    (grants : DataGrants rights ops s) (done : (execute ops s).ms = none) :
    ∃ events, Replay decodeChunk image base rights s ops events (execute ops s) := by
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
    have fetch := fetch_loaded byteImage pc fit parsed
    cases tail with
    | nil => exact ⟨_, .step live fetch form observedHere access (.nil _)⟩
    | cons op restOps =>
      have nextLive := execute_live_before (op :: restOps) (step i s) done
      have nextPC := form.next_pc live nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have still := keep_image byteImage entry form live observedHere access
      obtain ⟨_, later⟩ := ih rest nextPC still remaining done
      exact ⟨_, .step live fetch form observedHere access later⟩

theorem arguments_checked (i : CallIndex) :
    checkPath (argumentOffset i) (arguments (operation i)) = true := by
  have all : ∀ j : CallIndex, checkPath (argumentOffset j) (arguments (operation j)) = true := by
    decide +kernel
  exact all i

private theorem argument_no_data (reg : GPR) (slot : Slot) (t : Cpu) :
    Crypto.Poly1305.X86_64.localAccesses t (argument reg slot) = some [] := by
  by_cases coefficient : slot.val = 9 <;> simp [argument, coefficient,
    Crypto.P256.PointLoad.X86_64.moveArgument, Crypto.P256.PointLoad.X86_64.addressArgument,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem arguments_no_memory (op : Operation) (s : Cpu) :
    Crypto.Poly1305.X86_64.dataEvents (arguments op) s = some [] := by
  simp only [arguments, Crypto.Poly1305.X86_64.dataEvents, argument_no_data, Option.bind_some, Option.map_some]
  rfl

theorem argument_replay {base : Val} {authority : Authority} {s : Cpu} (i : CallIndex)
    (pc : s.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (byteImage : loaded image base s) (exec : CodeAuthority image base authority)
    (live : s.ms = none) :
    ∃ events, Replay decodeChunk image base authority s
      (arguments (operation i)) events (execute (arguments (operation i)) s) := by
  have grants : DataGrants authority (arguments (operation i)) s := by
    simp only [arguments, DataGrants]
    refine ⟨⟨[], argument_no_data _ _ _, by simp⟩, ⟨[], argument_no_data _ _ _, by simp⟩,
      ⟨[], rfl, by simp⟩, ⟨[], argument_no_data _ _ _, by simp⟩, trivial⟩
  exact path_replay (arguments_checked i) pc byteImage exec grants (prepare _ _ live).live

end Crypto.Secp256k1.PointDouble.X86_64
