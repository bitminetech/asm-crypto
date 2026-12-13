import Proofs.BlsPsi.X86ADXFragments

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (ScalarForm ScalarLeaf Event DataByte)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

def Traverse (base : Val) (authority : Authority) :
    Nat → List Instr → Cpu → List Event → Cpu → Prop
  | _, [] , s, events, out => events = [] ∧ out = s
  | off, code :: rest, s, events, out =>
      ∃ data later, s.rip = base+BitVec.ofNat 64 off ∧ s.ms = none ∧
        observes s code = some data ∧ PermittedAccesses authority s code data ∧
        events = (s.rip,code,data) :: later ∧
        Traverse base authority (off+code.len) rest (X86.step code s) later out

private theorem replay_step_keeps_code {base : Val} {a : Authority} {s : Cpu}
    {i : Instr} {data : List DataAccess} (code : loaded x86ADXInstructions base s)
    (entry : CodeAuthority x86ADXInstructions base a) (live : s.ms = none)
    (fetched : Crypto.X86_64.FieldReplay.fetch decodeChunk x86ADXInstructions base s = some i)
    (form : WrapperForm i) (seen : observes s i = some data) (hold : PermittedAccesses a s i data) :
    loaded x86ADXInstructions base (X86.step i s) := by
  have step : LinkedReplay (wrapper base) a s [(s.rip,i,data)] (X86.step i s) :=
    .step (r := ()) live fetched form seen hold (.nil _)
  exact step.keeps_code entry code

set_option maxRecDepth 16000 in
theorem replay_packet {base : Val} {a : Authority} {s t : Cpu} {off : Nat} {code : List Instr} {events}
    (exactCode : checkPacket off code = true) (loadedCode : loaded x86ADXInstructions base s)
    (entry : CodeAuthority x86ADXInstructions base a) (witness : Traverse base a off code s events t) :
    LinkedReplay (wrapper base) a s events t := by
  induction code generalizing s t off events with
  | nil => obtain ⟨rfl,rfl⟩ := witness; exact .nil _
  | cons i rest ih =>
    simp only [checkPacket,Bool.and_eq_true,decide_eq_true_eq] at exactCode
    obtain ⟨⟨⟨⟨parsed,fit⟩,bounded⟩,valid⟩,remaining⟩ := exactCode
    obtain ⟨data,later,pc,live,observed,grants,rfl,next⟩ := witness
    have decoded := fetch_loaded loadedCode pc bounded parsed
    have shape := supported_form valid
    have kept := replay_step_keeps_code loadedCode entry live decoded shape observed grants
    exact .step (r := ()) live decoded shape observed grants (ih remaining kept next)

end Crypto.BlsPsi.X86_64.ADX
