import Proofs.BlsFpCanonical.X86StandardGrants

namespace Crypto.BlsFpCanonical.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.BlsFpCanonical.Standard
open Crypto.Kzg.FrCanonical.X86_64 (observations)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (Replay)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def callEvent (s : Cpu) : Event := ((entered s).rip, call, [⟨true, (entered s).regs.get .rsp - 8#64, 8⟩])

theorem wrapper_observes {decoder : Array UInt8 → Option Instr} {bytes : List (Array UInt8)} {base : Val}
    {authority : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Replay decoder bytes base authority s ops events t) : events = observations ops s := by
  induction run with
  | nil => rfl
  | step _ _ _ access _ _ ih => simp only [observations, access, Option.getD_some, ← ih]

theorem Invocation.code_held {base : Val} (c : Invocation base) (i : Image) (j : Nat) (within : j < byteLength i.bytes) :
    (scope base c.cpu).protected (i.address base + BitVec.ofNat 64 j) := by
  cases i
  · exact .inl (.inl (caller_region_contains_offset _ c.codeValid j within))
  · exact .inl (.inr (.inl (caller_region_contains_offset _ c.calleeValid j within)))

structure Path {base : Val} (c : Invocation base) (a b d : List Event) : Prop where
  wrapper : Replay wrapperDecoder x86Instructions base c.authority c.cpu beforeCall a (entered c.cpu)
  inner : Crypto.BlsFpMul.X86_64.StandardCall.Replay (multiplyBase base) c.authority (called c.cpu)
    Crypto.BlsFpMul.X86_64.StandardCall.stagedCode b (multiplied c.cpu)
  tail : Replay wrapperDecoder x86Instructions base c.authority (multiplied c.cpu) afterCall d (finished c.cpu)
  linked : LinkedReplay base c.authority c.cpu (a ++ [callEvent c.cpu] ++ b ++ d) (finished c.cpu)

set_option maxRecDepth 16000 in
theorem native_path {base : Val} (c : Invocation base) : ∃ a b d, Path c a b d := by
  have atEntry : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have entry := entry_ready c.cpu c.live
  have status : ((Crypto.ChaCha20.X86_64.execute beforeCall) c.cpu).ms = none :=
    (congrArg Cpu.ms (entry_effect c.cpu c.live)).trans entry.live
  obtain ⟨a, first⟩ := wrapper_replay prefix_checked atEntry c.code c.wrapperCode c.prefix_grants status
  rw [entry_effect c.cpu c.live] at first
  have front := wrapper_linked first
  have wrapper := front.keeps_code c.wrapperCode c.code
  have callSite : (entered c.cpu).rip = base + 73#64 := entry.pc.trans (congrArg (· + 73#64) c.pc)
  have jumps := call_replay _ callSite wrapper entry.live c.target c.call_grants
  have step := step_call _ callSite entry.live c.target
  rw [← step] at jumps
  have edge : LinkedReplay base c.authority (entered c.cpu) [callEvent c.cpu] (called c.cpu) := jumps
  let pre := front.append edge
  let calleeGrant : CodeAuthority Crypto.BlsFpMul.Standard.x86Instructions (multiplyBase base) c.authority :=
    ⟨c.multiplyCode.code, c.multiplyCode.separate⟩
  have loadedCallee := pre.keeps_code calleeGrant c.multiplyImage
  have atCallee : (called c.cpu).rip = multiplyBase base + BitVec.ofNat 64 0 := by simpa using c.ready.pc
  obtain ⟨b, inner⟩ := Crypto.BlsFpMul.X86_64.StandardCall.fragment_replay Crypto.BlsFpMul.X86_64.StandardCall.image_checked
    atCallee loadedCallee c.multiplyCode (Crypto.BlsFpMul.X86_64.StandardCall.call_grants c.mul_inputs c.inner_grants)
    c.mul_result.live
  have child := multiply_linked inner
  have still := (pre.append child).keeps_code c.wrapperCode c.code
  obtain ⟨d, tail⟩ := wrapper_replay suffix_checked c.return_site still c.wrapperCode c.tail_grants c.return_facts.live
  have ended := wrapper_linked tail
  exact ⟨a, b, d, first, inner, tail, (pre.append child).append ended⟩

end Crypto.BlsFpCanonical.X86_64.StandardCall
