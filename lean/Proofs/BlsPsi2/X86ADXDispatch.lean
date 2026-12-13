import Proofs.BlsPsi2.X86ADXArguments
import Proofs.BlsG2Affine.X86Linked
import Proofs.BlsFp2MulFpStandard.X86Linked
import Proofs.BlsFp2NegStandard.X86Replay

namespace Crypto.BlsPsi2.X86_64.ADX

local instance featureProfileX86ADXDispatch : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.Keccak256 (byteLength)

inductive Child where
  | affine | scale | negate

def Child.site : Child → Nat
  | .affine => 133
  | .scale => 156
  | .negate => 218

def Child.delta : Child → Int
  | .affine => x86ShaAffineDelta
  | .scale => x86ShaMulDelta
  | .negate => x86ShaNegDelta

def Child.base (c : Child) (base : Val) : Val := base + BitVec.ofInt 64 c.delta

def Child.resume (c : Child) (base : Val) : Val :=
  base + BitVec.ofNat 64 (c.site+5)

def Child.call (c : Child) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (c.delta-Int.ofNat c.site-5))),5⟩

def Child.enter (c : Child) (base : Val) (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rsp (s.regs.get .rsp-8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp-8#64) (c.resume base)
    rip := c.base base}

theorem child_decodes (c : Child) :
    decodeAt decodeChunk x86ShaInstructions c.site = some c.call ∧
      c.site+5 ≤ byteLength x86ShaInstructions ∧ c.site < 2^64 := by
  cases c <;> decide +kernel

private theorem call_form (c : Child) : WrapperForm c.call := by
  refine .ordinary (.directCall _ rfl) ?_ ?_
  all_goals cases c <;> decide +kernel

theorem call_effect {base : Val} {s : Cpu} (c : Child)
    (pc : s.rip = base+BitVec.ofNat 64 c.site) (live : s.ms = none)
    (safe : canonical (c.base base) = true) :
    step c.call s = c.enter base s := by
  have next : s.rip+5#64 = c.resume base := by rw [pc,Child.resume,BitVec.ofNat_add,BitVec.add_assoc]
  have target : s.rip+5#64+BitVec.ofInt 64 (c.delta-Int.ofNat c.site-5) = c.base base := by
    rw [next,Child.resume,Child.base,BitVec.add_assoc]
    cases c <;> rfl
  unfold Child.call
  rw [step_call_rel _ live (by rwa [target]),Child.enter,target,next]
  rfl

theorem child_replay {base : Val} {s : Cpu} {a : Authority} (c : Child)
    (pc : s.rip = base+BitVec.ofNat 64 c.site) (live : s.ms = none)
    (code : loaded x86ShaInstructions base s) (entry : CodeAuthority x86ShaInstructions base a)
    (safe : canonical (c.base base) = true)
    (slot : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (wrapper base) a s [(s.rip,c.call,[⟨true,s.regs.get .rsp-8#64,8⟩])] (c.enter base s) := by
  obtain ⟨decoded,fits,bounded⟩ := child_decodes c
  have found := fetch_loaded code pc bounded decoded
  rw [← call_effect c pc live safe]
  refine .step (r := ()) live found (call_form c) ?_ ⟨packet_fetched_bytes pc entry fits,?_⟩ (.nil _)
  · cases c <;> rfl
  · intro access present p byte
    obtain rfl := List.mem_singleton.mp present
    exact slot p byte

def withCode (s : Cpu) (base : Val) : Cpu := {s with rip := base}

inductive Image where
  | wrapper
  | affine (i : Crypto.BlsG2Affine.X86_64.Image)
  | scale (i : Crypto.BlsFp2MulFpStandard.X86_64.ImageId)
  | negate (i : Crypto.BlsFp2NegStandard.X86_64.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86ShaInstructions
  | .affine i => i.bytes
  | .scale i => Crypto.BlsFp2MulFpStandard.X86_64.imageBytes true i
  | .negate i => i.bytes

def Image.address (i : Image) (s : Cpu) (base : Val) : Val :=
  match i with
  | .wrapper => base
  | .affine i => i.address (withCode s (Child.affine.base base))
  | .scale i => Crypto.BlsFp2MulFpStandard.X86_64.imageAddress true (Child.scale.base base) i
  | .negate i => i.address (withCode s (Child.negate.base base))

def Image.extent (i : Image) (s : Cpu) (base : Val) : Region :=
  ⟨i.address s base,byteLength i.bytes⟩

end Crypto.BlsPsi2.X86_64.ADX
