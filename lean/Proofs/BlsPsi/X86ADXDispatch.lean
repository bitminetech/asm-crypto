import Proofs.BlsPsi.X86ADXReplay

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.Keccak256 (byteLength)

inductive Child where
  | affine | negX | mulX | negY | mulY

def Child.site : Child → Nat
  | .affine => 137
  | .negX => 258
  | .mulX => 279
  | .negY => 397
  | .mulY => 420

def Child.delta : Child → Int
  | .affine => x86ADXAffineDelta
  | .mulX | .mulY => x86ADXMulDelta
  | .negX | .negY => x86ADXNegDelta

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
    decodeAt decodeChunk x86ADXInstructions c.site = some c.call ∧
      c.site+5 ≤ byteLength x86ADXInstructions ∧ c.site < 2^64 := by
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

theorem packet_fetched_bytes {base : Val} {a : Authority} {s : Cpu} {i : Instr}
    {off : Nat} (atSite : s.rip = base+BitVec.ofNat 64 off)
    (entry : CodeAuthority x86ADXInstructions base a) (bounds : off+i.len ≤ Crypto.Keccak256.byteLength x86ADXInstructions) :
    ∀ p, DataByte (⟨false,s.rip,i.len⟩ : DataAccess) p → canonical p = true ∧ a.executable p := by
  intro p h
  rcases h with ⟨j,range,rfl⟩
  change j < i.len at range
  rw [atSite,BitVec.add_assoc,← BitVec.ofNat_add]
  exact entry.code _ (by omega)

theorem child_replay {base : Val} {s : Cpu} {a : Authority} (c : Child)
    (pc : s.rip = base+BitVec.ofNat 64 c.site) (live : s.ms = none)
    (code : loaded x86ADXInstructions base s) (entry : CodeAuthority x86ADXInstructions base a)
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

end Crypto.BlsPsi.X86_64.ADX
