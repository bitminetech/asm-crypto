import Proofs.X25519.X86InverseRegions

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (savedReg platformState)
open Crypto.X25519.Invert (RepresentsInverse)
open Crypto.X25519.Invert.X86_64
  (CodeState CodeRights TableRights EntryRegions LinkedReplay boundary boundaryEvents fullStack returnSlot resultRegion
   inputWords outputWords)

def inverseBase (base : Val) := base + BitVec.ofNat 64 (routineOffset .invert)

def inverseReturn (s : Cpu) : Cpu := boundary (called inverseSite s)

structure InverseCall (base : Val) (authority : Authority) (s out : Cpu) : Prop where
  entry : CallEffect base inverseSite s
  images : CodeState (inverseBase base) (called inverseSite s)
  rights : CodeRights (inverseBase base) authority
  table : TableRights (inverseBase base) authority
  regions : EntryRegions authority (called inverseSite s)
  body : LinkedReplay (inverseBase base) authority (called inverseSite s)
    (boundaryEvents (called inverseSite s)) out
  answer : RepresentsInverse (fieldImage s .z2) (fieldImage out .temp)
  pc : out.rip = base + 875#64
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.ms = none
  nativeSaved : ∀ i : Fin 6, out.regs.get (savedReg i) = (called inverseSite s).regs.get (savedReg i)
  platform : platformState out = platformState (called inverseSite s)
  bytes : ∀ p, ¬(fullStack (called inverseSite s)).Contains p →
    ¬(resultRegion (called inverseSite s)).Contains p → out.mem.read p = (called inverseSite s).mem.read p

theorem inverse_call {base : Val} {authority : Authority} {s : Cpu}
    (effect : CallEffect base inverseSite s)
    (code : CodeState (inverseBase base) (called inverseSite s)) (rights : CodeRights (inverseBase base) authority)
    (table : TableRights (inverseBase base) authority)
    (area : InverseArea authority (s.regs.get .rsp)) (resume : canonical (base + 875#64) = true) :
    InverseCall base authority s (inverseReturn s) := by
  let entered := called inverseSite s
  have nativePC : entered.rip = inverseBase base := effect.nativePC
  have linkWord : entered.mem.readSize .q (entered.regs.get .rsp) = base + 875#64 := by
    have callLink := effect.link
    change _ = base + 870#64 + 5#64 at callLink
    simpa only [BitVec.add_assoc] using callLink
  obtain ⟨regions, linkApart⟩ := inverse_regions effect area
  obtain ⟨path, native, preserved⟩ :=
    InverseAuthority.execute entered nativePC effect.live code rights table regions
      (by rwa [linkWord]) linkApart
  have stack : (inverseReturn s).regs.get .rsp = s.regs.get .rsp :=
    native.stack.trans (effect.stack ▸ BitVec.sub_add_cancel (s.regs.get .rsp) 8#64)
  refine ⟨effect, code, rights, table, regions, InverseAuthority.widen path, ?_, native.pc.trans linkWord, stack, native.live,
    native.saved, native.platform, preserved⟩
  have argument : (inputWords entered).bytes = fieldImage s .z2 := effect.field_inputs 0 .z2 (by rfl)
  have result : (outputWords entered (inverseReturn s)).bytes = fieldImage (inverseReturn s) .temp := by
    rw [outputWords, fieldImage_words, stack]
    exact congrArg (fun p => (Crypto.X25519.Add.X86_64.memoryWords (inverseReturn s) p).bytes)
      (effect.pointers 1 .temp (by rfl))
  rw [← argument, ← result]
  unfold RepresentsInverse
  change EthLib.Base.ByteOrder.ofLE (outputWords entered (boundary entered)).bytes % _ = _
  rw [native.value]
  exact Crypto.X25519.Invert.representative_mod _

end Crypto.X25519.Ladder.X86_64
