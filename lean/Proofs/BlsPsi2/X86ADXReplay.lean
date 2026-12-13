import Proofs.BlsPsi2.X86ADXWrapper

namespace Crypto.BlsPsi2.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (ScalarForm ScalarLeaf Event DataByte)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

def scalarForm : Op → Option ScalarForm
  | .mov sz d s => some (.mov sz d s)
  | .bin k sz d s => some (.bin k sz d s)
  | .lea sz d addr => some (.lea sz d addr)
  | .push .q (.reg r false) => some (.push r)
  | .pop .q (.reg r false) => some (.pop r)
  | .un .dec sz d => some (.count false sz d)
  | .jcc cc dst => some (.branch cc dst)
  | .ret => some .ret
  | _ => none

private theorem scalar_eq {op : Op} {f : ScalarForm} (h : scalarForm op = some f) : f.op = op := by
  unfold scalarForm at h
  split at h <;> simp_all [ScalarForm.op]
  all_goals (subst f; rfl)

def supported (i : Instr) : Bool :=
  if i = setFinite ∨ i = negateMask then true
  else match i with
    | ⟨.call (.rel _), 5⟩ => true
    | _ => (scalarForm i.op).isSome

private theorem ordinary_shape {i : Instr} (nSet : i ≠ setFinite) (nNeg : i ≠ negateMask)
    (s : supported i = true) : Crypto.X25519.Invert.X86_64.LinkedForm i := by
  unfold supported at s
  simp only [not_or.mpr ⟨nSet,nNeg⟩,if_false] at s
  split at s
  · exact .directCall _ rfl
  · obtain ⟨f,h⟩ := Option.isSome_iff_exists.mp s
    exact .localInstruction (.scalar ⟨f,(scalar_eq h).symm⟩)

theorem supported_form {i : Instr} (s : supported i = true) : WrapperForm i := by
  by_cases set : i = setFinite
  · subst i; exact .setMask
  · by_cases neg : i = negateMask
    · subst i; exact .negate
    · exact .ordinary (ordinary_shape set neg s) set neg

def checkPacket : Nat → List Instr → Bool
  | _, [] => true
  | off, op :: rest => decide (decodeAt decodeChunk x86ShaInstructions off = some op) &&
      decide (off+op.len ≤ byteLength x86ShaInstructions) && decide (off < 2^64) &&
      supported op && checkPacket (off+op.len) rest

def Traverse (base : Val) (authority : Authority) :
    Nat → List Instr → Cpu → List Event → Cpu → Prop
  | _, [] , s, events, out => events = [] ∧ out = s
  | off, code :: rest, s, events, out =>
      ∃ data later, s.rip = base+BitVec.ofNat 64 off ∧ s.ms = none ∧
        observes s code = some data ∧ PermittedAccesses authority s code data ∧
        events = (s.rip,code,data) :: later ∧
        Traverse base authority (off+code.len) rest (X86.step code s) later out

private theorem replay_step_keeps_code {base : Val} {a : Authority} {s : Cpu}
    {i : Instr} {data : List DataAccess} (code : loaded x86ShaInstructions base s)
    (entry : CodeAuthority x86ShaInstructions base a) (live : s.ms = none)
    (fetched : Crypto.X86_64.FieldReplay.fetch decodeChunk x86ShaInstructions base s = some i)
    (form : WrapperForm i) (seen : observes s i = some data) (hold : PermittedAccesses a s i data) :
    loaded x86ShaInstructions base (X86.step i s) := by
  have step : LinkedReplay (wrapper base) a s [(s.rip,i,data)] (X86.step i s) :=
    .step (r := ()) live fetched form seen hold (.nil _)
  exact step.keeps_code entry code

set_option maxRecDepth 16000 in
theorem replay_packet {base : Val} {a : Authority} {s t : Cpu} {off : Nat} {code : List Instr} {events}
    (exactCode : checkPacket off code = true) (loadedCode : loaded x86ShaInstructions base s)
    (entry : CodeAuthority x86ShaInstructions base a) (witness : Traverse base a off code s events t) :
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

end Crypto.BlsPsi2.X86_64.ADX
