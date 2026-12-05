import Proofs.BlsFp2Mul.X86Linked
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.BlsFp2Mul.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (Replay fragment_replay checkFragment DataGrants)
open Crypto.HMACSHA256.X86_64 (returnCode)

def wrapperShape (i : Instr) : Bool :=
  match i.op with
  | .bin .. | .lea .. | .mov .. | .push .. | .pop .. | .ret => true
  | _ => false

private theorem wrapper_replay {s t : Cpu} {ops : List Instr} {events : List Event}
    {base : Val} {a : Authority} (h : Replay x86Instructions base a s ops events t)
    (checked : ops.all wrapperShape = true) :
    Crypto.X86_64.FieldReplay.Replay Image.wrapper.decoder x86Instructions base a s ops events t := by
  induction h with
  | nil => exact .nil _
  | @step s t i tail events data live fetch form observe grants _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    have access : Crypto.BlsFpNeg.X86_64.localAccesses s i =
        Crypto.P256.ModAdd.X86_64.dataAccesses s i := by
      rcases i with ⟨op, len⟩
      cases op <;> simp [wrapperShape] at checked
      all_goals rfl
    have localForm : Crypto.BlsFpNeg.X86_64.LocalForm i := by
      cases form with
      | scalar scalar => exact .scalar scalar
      | select _ _ _ _ _ same => simp [same, wrapperShape] at checked
      | selectRegister _ _ _ _ same => simp [same, wrapperShape] at checked
    exact .step live fetch localForm (access.trans observe) grants (ih checked.2)

theorem wrapper_fragment {start curr next : Cpu} {a : Authority} {off : Nat} {ops : List Instr}
    (mapped : Placed start curr a) (checked : checkFragment x86Instructions off ops = true)
    (pc : curr.rip = start.rip + BitVec.ofNat 64 off) (allowed : DataGrants a ops curr)
    (scalar : ops.all wrapperShape = true) (value : execute ops curr = next) (live : next.ms = none) :
    ∃ events, Replay x86Instructions start.rip a curr ops events next ∧ Path start a curr events next := by
  obtain ⟨events, segment⟩ := fragment_replay (s := curr) checked pc (mapped.image .wrapper)
    (mapped.code .wrapper) allowed (value.symm ▸ live)
  rw [value] at segment
  refine ⟨events, segment, ?_⟩
  rw [← List.append_nil events]
  exact .segment .wrapper (wrapper_replay segment scalar) (.nil _)

open Crypto.AES128CTR.X86_64 (observations ctrAccesses)

private theorem wrapper_accesses (s : Cpu) (i : Instr) (wrapper : wrapperShape i = true) :
    Crypto.P256.ModAdd.X86_64.dataAccesses s i = ctrAccesses s i := by
  cases i with | mk op len =>
    cases op <;> simp [wrapperShape] at wrapper
    all_goals rfl

theorem wrapper_observation {s out : Cpu} {base : Val} {a : Authority}
    {bytes : List (Array UInt8)} {ops : List Instr} {e : List Event}
    (run : Replay bytes base a s ops e out) (wrapper : ops.all wrapperShape = true) :
    e = observations ops s := by
  induction run with
  | nil => rfl
  | @step s _ i tail events data _ _ _ seen _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at wrapper
    rw [wrapper_accesses s i wrapper.1] at seen
    simp only [observations, seen, Option.getD_some, ih wrapper.2]

open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

def CallSite.prepareOffset : CallSite → Nat
  | .firstProduct => 26
  | .secondProduct => 43
  | .leftSum => 62
  | .rightSum => 80
  | .crossProduct => 102
  | .removeFirst => 125
  | .removeSecond => 144
  | .realDifference => 164

set_option maxRecDepth 16000 in
theorem argument_fragments (site : CallSite) :
    checkFragment x86Instructions (CallSite.prepareOffset site) (operationArgs site) = true ∧
    (operationArgs site).all wrapperShape = true := by
  cases site <;> decide +kernel

set_option maxRecDepth 16000 in
theorem wrapper_fragments :
    (checkFragment x86Instructions 0 savePointers = true ∧ savePointers.all wrapperShape = true) ∧
    (checkFragment x86Instructions 181 outputCopy = true ∧ outputCopy.all wrapperShape = true) ∧
    (checkFragment x86Instructions 274 (returnCode 200#64 7) = true ∧
      (returnCode 200#64 7).all wrapperShape = true) := by
  decide +kernel

theorem enter_site {s u : Cpu} {authority : Authority} (site : CallSite)
    (placement : Placed s u authority) (pc : u.rip = s.rip + BitVec.ofNat 64 site.x86Offset)
    (live : u.ms = none) (callee : canonical (x86Callee site s.rip) = true)
    (stack : ∀ i, i < 8 → canonical (u.regs.get .rsp - 8#64 + BitVec.ofNat 64 i) = true ∧
        authority.writable (u.regs.get .rsp - 8#64 + BitVec.ofNat 64 i)) :
    Path s authority u [callEvent site u] (x86Entered site s.rip u) := by
  have grants : PermittedAccesses authority u (x86Op site) (callEvent site u).2.2 := by
    constructor
    · rintro p ⟨i, fits, rfl⟩
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply (placement.code .wrapper).code
      have within : i < 5 := by cases site <;> exact fits
      have length : byteLength Image.wrapper.bytes = 292 := by decide +kernel
      rw [length]
      cases site <;> simp only [CallSite.x86Offset] <;> omega
    · intro access member p inside
      change access ∈ [⟨true, u.regs.get .rsp - 8#64, 8⟩] at member
      obtain rfl := List.mem_singleton.mp member
      obtain ⟨i, fit, rfl⟩ := inside
      exact stack _ fit
  exact .call site live (fetch_loaded (placement.image .wrapper) pc (call_cert site).2 (call_cert site).1)
    pc callee grants (.nil _)

end Crypto.BlsFp2Mul.X86_64
