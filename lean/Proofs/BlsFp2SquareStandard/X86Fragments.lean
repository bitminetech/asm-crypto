import Proofs.BlsFp2SquareStandard.X86Invocation
import Proofs.Poly1305.X86CallerFrame
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.BlsFp2SquareStandard.X86_64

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

theorem wrapper_fragment {sha : Bool} {start curr next : Cpu} {a : Authority} {off : Nat} {ops : List Instr}
    (mapped : Placed sha start curr a) (checked : checkFragment (imageBytes sha .wrapper) off ops = true)
    (pc : curr.rip = start.rip + BitVec.ofNat 64 off) (allowed : DataGrants a ops curr)
    (value : execute ops curr = next) (live : next.ms = none) :
    ∃ events, Replay (imageBytes sha .wrapper) start.rip a curr ops events next ∧ Path sha start a curr events next := by
  obtain ⟨events, segment⟩ := fragment_replay (s := curr) checked pc (mapped.image .wrapper)
    (mapped.code .wrapper) allowed (value.symm ▸ live)
  rw [value] at segment
  exact ⟨events, segment, wrapper_family segment⟩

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

set_option maxRecDepth 16000 in
theorem argument_fragments (sha : Bool) (site : Site) :
    checkFragment (imageBytes sha .wrapper) (prepareOffset site) (arguments site) = true ∧
    (arguments site).all wrapperShape = true := by
  cases sha <;> cases site <;> decide +kernel

set_option maxRecDepth 16000 in
theorem wrapper_fragments (sha : Bool) :
    (checkFragment (imageBytes sha .wrapper) 0 capture = true ∧ capture.all wrapperShape = true) ∧
    (checkFragment (imageBytes sha .wrapper) 112 (returnCode 200#64 7) = true ∧
      (returnCode 200#64 7).all wrapperShape = true) := by
  cases sha <;> decide +kernel

def callEvent (site : Site) (s : Cpu) : Event :=
  (s.rip, x86Op site, [⟨true, s.regs.get .rsp - 8#64, 8⟩])

private theorem call_cert (sha : Bool) (site : Site) :
    Crypto.X86_64.FieldReplay.decodeAt (imageDecoder .wrapper) (imageBytes sha .wrapper) site.x86Offset = some (x86Op site) ∧
    site.x86Offset < 2^64 := by
  cases sha <;> cases site <;> decide +kernel

theorem enter_site {sha : Bool} {s u : Cpu} {authority : Authority} (site : Site)
    (placement : Placed sha s u authority) (pc : u.rip = s.rip + BitVec.ofNat 64 site.x86Offset)
    (live : u.ms = none) (callee : canonical (x86Callee site s.rip) = true)
    (stack : ∀ i, i < 8 → canonical (u.regs.get .rsp - 8#64 + BitVec.ofNat 64 i) = true ∧
        authority.writable (u.regs.get .rsp - 8#64 + BitVec.ofNat 64 i)) :
    Path sha s authority u [callEvent site u] (x86Entered site s.rip u) := by
  have grants : PermittedAccesses authority u (x86Op site) (callEvent site u).2.2 := by
    constructor
    · rintro p ⟨i, fits, rfl⟩
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply (placement.code .wrapper).code
      have within : i < 5 := by cases site <;> exact fits
      have length : byteLength (imageBytes sha .wrapper) = 130 := by cases sha <;> decide +kernel
      rw [length]
      cases site <;> simp only [Site.x86Offset] <;> omega
    · intro access member p inside
      change access ∈ [⟨true, u.regs.get .rsp - 8#64, 8⟩] at member
      obtain rfl := List.mem_singleton.mp member
      obtain ⟨i, fit, rfl⟩ := inside
      exact stack _ fit
  have fetched := fetch_loaded (placement.image .wrapper) pc (call_cert sha site).2 (call_cert sha site).1
  rw [← call_effect site s.rip u live pc callee]
  exact .step (r := ImageId.wrapper) live fetched (.call _) (by cases site <;> rfl) grants (.nil _)

end Crypto.BlsFp2SquareStandard.X86_64
