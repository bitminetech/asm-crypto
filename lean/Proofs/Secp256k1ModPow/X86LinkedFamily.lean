import Proofs.Secp256k1ModPow.X86ChildResult
import Proofs.X25519Invert.X86Fragments
import Proofs.X25519Invert.X86Platform
import Proofs.X86_64.LinkedExecution

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64 (ScalarForm)
open Crypto.X25519.Invert.X86_64 (LinkedForm linked_platform isVariableShift shiftByCL shift_data)
open Crypto.Poly1305.X86_64 (LocalForm localAccesses localAccesses_overlay operationChecked operation_checked)

inductive Image where
  | power | multiply

def familyAt (base : Val) : Family Image where
  bytes
    | .power => instructions
    | .multiply => Crypto.Ed25519.ScalarMulImage.X86_64.instructions
  address
    | .power => base
    | .multiply => base + BitVec.ofNat 64 multiplierOffset
  decoder
    | .power => decodeChunk
    | .multiply => Crypto.Kzg.FrMul.X86_64.decodeChunk
  form
    | .power => LinkedForm
    | .multiply => Crypto.Kzg.FrMul.X86_64.LocalForm
  observes
    | .power => localAccesses
    | .multiply => Crypto.Kzg.FrMul.X86_64.dataAccesses
  observes_overlay := by
    intro r s m i
    cases r
    · exact localAccesses_overlay s m i
    · exact Crypto.Kzg.FrMul.X86_64.local_accesses_overlay s m i
  memory_effect := by
    intro r i form s other data live seen agreement
    cases r
    · exact LinkedForm.memory_effect form s other data live seen agreement
    · exact Crypto.Kzg.FrMul.X86_64.memory_effect i s other data form live seen agreement
  platform := by
    intro r i form s live
    cases r
    · exact linked_platform form s live
    · exact Crypto.Kzg.FrMul.X86_64.LocalForm.platform form live

theorem lift_product_replay {base : Val} {a : Authority} {s t : Cpu} {ops events}
    (run : Crypto.X86_64.LocalReplay.Replay Crypto.Ed25519.ScalarMulImage.X86_64.instructions (base + BitVec.ofNat 64 multiplierOffset) a s ops events t) :
    LinkedReplay (familyAt base) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step before out op ops events data live fetched form observed rights rest ih =>
    let img := familyAt base
    have decoded : Crypto.X86_64.FieldReplay.fetch (img.decoder .multiply) (img.bytes .multiply)
        (img.address .multiply) before = some op := fetched
    exact LinkedReplay.step (family := img) (r := Image.multiply) live decoded form observed rights ih

def checkForm (i : Instr) : Bool := decide (i = decrement) || isVariableShift i || operationChecked i.op

theorem decrement_scalar : LocalForm decrement :=
  .scalar ⟨ScalarForm.count false .q (.reg .r13), rfl⟩

private theorem checked_shift {i : Instr} (h : isVariableShift i = true) : i = shiftByCL := by
  unfold isVariableShift at h
  split at h
  · rfl
  · contradiction

theorem checked_form {i : Instr} (h : checkForm i = true) : LinkedForm i := by
  simp only [checkForm, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (e | shift) | ordinary
  · subst i; exact .localInstruction decrement_scalar
  · exact .variableShift (checked_shift shift)
  · exact .localInstruction (operation_checked ordinary)

def linear (i : Instr) : Bool := isVariableShift i || Crypto.X86_64.linear i

theorem next_pc {i : Instr} {s : Cpu} (form : checkForm i = true)
    (live : s.ms = none) (next : (step i s).ms = none) (seq : linear i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  rcases Bool.or_eq_true_iff.mp seq with shift | ordinary
  · obtain rfl := checked_shift shift
    exact (shift_data s live).2.1
  · simp only [checkForm, Bool.or_eq_true, decide_eq_true_eq] at form
    rcases form with (dec | shift) | basic
    · subst i; exact decrement_scalar.next_pc live next ordinary
    · obtain rfl := checked_shift shift
      exact (shift_data s live).2.1
    · exact (operation_checked basic).next_pc live next ordinary

end Crypto.Secp256k1.ModPow.X86_64
