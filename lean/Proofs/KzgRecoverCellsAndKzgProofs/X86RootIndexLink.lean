import Proofs.KzgRecoverCellsAndKzgProofs.X86DescendSafe
import Proofs.KzgTrustedSetupOfBytes.X86RevRun

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.RootIndex

open Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState linear)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses localAccesses_overlay local_memory_effect)
open Crypto.BlsG1Neg.X86_64 (wrapper_form)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open Crypto.X86_64.Linked (CodeAuthority)
open private earlier_live from Proofs.KzgTrustedSetupOfBytes.X86Arithmetic

def family (fast : Bool) (base : Val) : Family Unit :=
  {arithmeticFamily fast base with
    bytes := fun _ => Calls.bytes fast .recover
    decoder := fun _ => Crypto.Kzg.BatchImages.X86_64.decodeChunk}

def located (fast : Bool) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
      decide (decodeAt Crypto.Kzg.BatchImages.X86_64.decodeChunk (Calls.bytes fast .recover) off = some i ∧ off + i.len ≤ byteLength (Calls.bytes fast .recover) ∧ off < 2 ^ 64) &&
        (tail.isEmpty || linear i) && located fast (off + i.len) tail

theorem linked (fast : Bool) : located fast 513 reverseBody = true := by
  cases fast <;> decide +kernel

theorem arithmetic_linked {fast : Bool} {base : Val} {rights : Authority} {s : Cpu}
    {off : Nat} {ops : List Instr} (check : located fast off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (image : loaded (Calls.bytes fast .recover) base s)
    (entry : CodeAuthority (Calls.bytes fast .recover) base rights)
    (pure : ∀ i ∈ ops, Arithmetic i ∧ ∀ u, localAccesses u i = some [])
    (done : (execute ops s).ms = none) :
    LinkedReplay (family fast base) rights s (log ops s.rip) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [located,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨⟨parsed,size,fit⟩,seq⟩,rest⟩ := check
    obtain ⟨form,empty⟩ := pure i List.mem_cons_self
    have access : PermittedAccesses rights s i [] := by
      refine ⟨?_,by simp⟩
      rintro _ ⟨j,inside,rfl⟩
      change j < i.len at inside
      rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
      exact entry.code _ (by omega)
    have live := earlier_live (i :: tail) s done
    have fetch := fetch_loaded image pc fit parsed
    rw [log]
    refine .step (r := ()) live fetch form (empty s) access ?_
    cases tail with
    | nil => exact .nil _
    | cons op more =>
      have nextLive := earlier_live (op :: more) (step i s) done
      have nextPC := form.next live nextLive (by simpa using seq)
      rw [← nextPC]
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have still : loaded (Calls.bytes fast .recover) base (step i s) := by
        unfold loaded
        rw [form.memory live (empty s)]
        exact image
      exact ih rest nextPC still (fun j hj => pure j (List.mem_cons_of_mem _ hj)) done

#print axioms linked
#print axioms arithmetic_linked

end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.RootIndex
