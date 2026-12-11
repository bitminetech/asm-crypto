import Proofs.BlsFp12Conjugate.X86Grants
import Proofs.BlsFp6NegStandard.X86Run

namespace Crypto.BlsFp12Conjugate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses returnCode)
open Crypto.P256.ModAdd.X86_64 (Replay)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 20000

private theorem call_grants (s : Cpu) (b : Boundary s) {a : Authority} (allowed : Grants s a)
    (mapped : Placed s (prepared s) a) (head : Prepared s (prepared s)) :
    PermittedAccesses a (prepared s) call (callEvent .outer (prepared s)).2.2 := by
  constructor
  · rintro p ⟨i, inside, rfl⟩
    rw [head.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply (mapped.code .wrapper).code
    change i < 5 at inside
    rw [show byteLength (Image.bytes .wrapper) = 565 by decide +kernel]
    omega
  · intro data listed p inside
    change data ∈ [⟨true, (prepared s).regs.get .rsp - 8#64, 8⟩] at listed
    obtain rfl := List.mem_singleton.mp listed
    obtain ⟨i, fit, rfl⟩ := inside
    have addr : (prepared s).regs.get .rsp - 8#64 = (nestedLink s).base := by
      rw [head.stack, nested_link_addr, BitVec.sub_sub]
      rfl
    rw [addr]
    apply allowed.stackWrite _ ∘ nested_link_in_stack s b _
    exact caller_region_contains_offset _ (slice_valid _ 128 8 b.stackValid
      (by change 128+8 ≤ 192; decide) (by decide)) i fit

section

attribute [local irreducible] child

theorem callee_grants (s : Cpu) (b : Boundary s) {a : Authority} (allowed : Grants s a)
    (ready : CalleeReady s) : Crypto.BlsFp6NegStandard.X86_64.Grants (child s) a := by
  constructor
  · have src : Crypto.BlsFp6NegStandard.X86_64.left (child s) = high (input s) :=
      congrArg (fun base => Region.mk base 288)
        (show (child s).regs.get .rdi = highAddress (input s) from ready.source)
    rw [src]
    exact fun p hit => allowed.source p (held_high b.sourceValid hit)
  · rw [ready.modulusRegion]
    exact allowed.constants
  · rw [ready.stack]
    exact fun p hit => allowed.stackRead p (nested_stack_in_stack s b p hit)
  · rw [ready.stack]
    exact fun p hit => allowed.stackWrite p (nested_stack_in_stack s b p hit)
  · have dst : Crypto.BlsFp6NegStandard.X86_64.destination (child s) = high (output s) :=
      congrArg (fun base => Region.mk base 288)
        (show (child s).regs.get .rsi = highAddress (output s) from ready.target)
    rw [dst]
    exact fun p hit => allowed.output p (held_high b.outputValid hit)
  · rw [ready.link]
    exact fun p hit => allowed.stackRead p (nested_link_in_stack s b p hit)

end

structure Trace where
  startEvents : List Event
  branch : Event
  inner : Crypto.BlsFp6NegStandard.X86_64.Trace
  suffix : List Event

def Trace.events (t : Trace) : List Event := t.startEvents ++ [t.branch] ++ t.inner.events ++ t.suffix

structure Routes (s : Cpu) (a : Authority) (t : Trace) : Prop where
  start : Replay x86Instructions s.rip a s beforeCall t.startEvents (prepared s)
  branch : t.branch = callEvent .outer (prepared s)
  inner : Crypto.BlsFp6NegStandard.X86_64.Routes (child s) a t.inner
  finish : Replay x86Instructions s.rip a (afterNeg s) (returnCode 8#64 4) t.suffix (complete s)

theorem after_pc (s : Cpu) (ready : CalleeReady s) (done : Fp6Outcome (child s) (afterNeg s)) :
    (afterNeg s).rip = resume s.rip := by
  rw [done.pc]
  exact called_return s.rip (prepared s)

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 14000 in
theorem native_path (s : Cpu) (b : Boundary s) {a : Authority} (allowed : Grants s a)
    (mapped : Placed s s a) (head : Prepared s (prepared s)) (ready : CalleeReady s)
    (done : Fp6Outcome (child s) (afterNeg s)) (finish : SerialABI s) :
    ∃ t, Routes s a t ∧ Path s a s t.events (complete s) := by
  have beginning : s.rip = s.rip + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  obtain ⟨pre, preReplay, prePath⟩ := wrapper_fragment mapped fragments.1.1 beginning
    (prefix_grants s b a allowed) fragments.1.2 (rfl : execute beforeCall s = prepared s) head.live
  have atCall := prePath.keeps_placed mapped
  let c := child s
  have site : c.rip = calleeAddr s.rip := rfl
  have pushPath : Path s a (prepared s) [callEvent .outer (prepared s)] c :=
    .call .outer head.live
      (fetch_loaded (atCall.image .wrapper) head.pc (call_cert .outer).2 (call_cert .outer).1)
      head.pc b.callTarget (call_grants s b allowed atCall head) (.nil _)
  have atChild := (pushPath.keeps_placed atCall).for_child site
  obtain ⟨inner, routes, innerPath⟩ := Crypto.BlsFp6NegStandard.X86_64.run _ ready.boundary atChild
    (callee_grants s b allowed ready)
  have lifted : Path s a c inner.events (afterNeg s) := Path.child site innerPath
  have atFinish := lifted.keeps_placed (pushPath.keeps_placed atCall)
  obtain ⟨post, postReplay, postPath⟩ := wrapper_fragment atFinish fragments.2.1 (after_pc s ready done)
    (leave_grants s b a allowed ready done) fragments.2.2
    (rfl : execute (returnCode 8#64 4) (afterNeg s) = complete s) finish.live
  exact ⟨⟨pre, _, inner, post⟩, ⟨preReplay, rfl, routes, postReplay⟩,
    ((prePath.append pushPath).append lifted).append postPath⟩

end Crypto.BlsFp12Conjugate.X86_64
