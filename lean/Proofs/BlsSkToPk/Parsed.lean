import Proofs.BlsSkToPk.Input
import Proofs.BlsSkToPk.Stack

namespace Crypto.BlsSkToPk
open Crypto.Baseline (Region Address)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.BlsSecretKey (KeyBytes keyValue)

structure Parsed (key : KeyBytes) (f : Stack) (m n : Arm64.Memory) : Prop where
  value : accepted key = true → (readLimbs n f.low).value = keyValue key
  frame : ∀ p, ¬f.scalar.Contains p → n.cells p = m.cells p
  failure : accepted key = false → n = m

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem optional_frame (m n : Arm64.Memory) (p : Address) (ok : Bool)
    (cell : n.cells p = m.cells p) : (if ok then n else m).cells p = m.cells p := by
  cases ok
  · rfl
  · exact cell

theorem frame_word (f : Stack) (valid : f.scalar.Valid) (m : Arm64.Memory)
    (p : Address) (away : ¬f.scalar.Contains p) (w : Crypto.P256.ModAdd.Words) :
    (writeLimbs m f.low w).cells p = m.cells p := by
  have d := caller_outside_delta _ valid p away
  rw [Stack.scalar_eq] at d
  rw [writeLimbs]
  exact writeWords_outside _ _ _ 4 p d

theorem parsed_rule (m : Arm64.Memory) (src dst : Address) :
    parsed m src dst =
      if accepted (digestAt m src) then writeLimbs m dst (Crypto.Kzg.FrFromDigest.digestWords m src)
      else m := by rw [parsed]

theorem parsed_frame (f : Stack) (valid : f.scalar.Valid) (m : Arm64.Memory)
    (src p : Address) (away : ¬f.scalar.Contains p) :
    (parsed m src f.low).cells p = m.cells p := by
  rw [parsed_rule]
  exact optional_frame _ _ _ _ (frame_word f valid m p away _)

theorem parse_spec {key : KeyBytes} {f : Stack} {src : Address} {m n : Arm64.Memory}
    (valid : f.scalar.Valid) (digest : digestAt m src = key)
    (effect : n = parsed m src f.low) : Parsed key f m n := by
  rw [effect,← digest]
  refine ⟨parsed_scalar m src f.low,parsed_frame f valid m src,?_⟩
  intro h
  rw [parsed_rule, if_neg (by rw [h]; decide)]

end Crypto.BlsSkToPk
