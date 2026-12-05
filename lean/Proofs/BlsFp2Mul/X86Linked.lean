import Proofs.BlsFp2Mul.X86Entry
import Proofs.BlsFpMul.X86Replay
import Proofs.BlsFp2Sub.X86Replay
import Proofs.BlsFp2Add.X86Replay
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.BlsFp2Mul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event Environment ReportedAccess MemoryEffect platformState scalar_platform_frame)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event returnCode)
open Crypto.P256.ModAdd.X86_64 (checkFragment)
open Crypto.X86_64.FieldReplay (Replay ScheduledExecution loaded fetch decodeAt fetch_loaded fetch_agrees)
open Crypto.BlsFpNeg.X86_64 (local_memory_effect LocalForm)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Keccak256 (byteLength)

inductive Image where
  | wrapper | subtract | addition | montgomery

def Image.decoder : Image → Array UInt8 → Option Instr
  | .wrapper => Crypto.P256.ModAdd.X86_64.decodeChunk
  | .subtract => Crypto.BlsFpSub.X86_64.decodeChunk
  | .addition => Crypto.P256.ModAdd.X86_64.decodeChunk
  | .montgomery => Crypto.Kzg.FrMul.X86_64.decodeChunk

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86Instructions
  | .subtract => Crypto.BlsFpSub.x86Instructions
  | .addition => Crypto.BlsFpAdd.x86Instructions
  | .montgomery => Crypto.BlsFpMul.x86Instructions

def Image.address (s : Cpu) : Image → Val
  | .wrapper => s.rip
  | .subtract => x86Callee .realDifference s.rip
  | .addition => x86Callee .leftSum s.rip
  | .montgomery => x86Callee .firstProduct s.rip

def callEvent (site : CallSite) (s : Cpu) : Event :=
  (s.rip, (x86Op site), [⟨true, s.regs.get .rsp - 8#64, 8⟩])

set_option maxRecDepth 18000 in
theorem call_cert (site : CallSite) :
    decodeAt Image.wrapper.decoder Image.wrapper.bytes site.x86Offset = some (x86Op site) ∧ site.x86Offset < 2 ^ 64 := by
  cases site <;> decide +kernel

abbrev ModularReplay := Crypto.P256.ModAdd.X86_64.Replay
abbrev ModularSchedule := Crypto.P256.ModAdd.X86_64.ScheduledExecution

inductive Path (start : Cpu) (authority : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Path start authority s [] s
  | segment {curr mid out : Cpu} {ops : List Instr} {head rest : List Event}
      (image : Image) (front : Replay image.decoder image.bytes (image.address start) authority curr ops head mid)
      (tail : Path start authority mid rest out) : Path start authority curr (head ++ rest) out
  | modular {curr mid out : Cpu} {ops : List Instr} {head rest : List Event}
      (front : ModularReplay Image.addition.bytes (Image.addition.address start) authority curr ops head mid)
      (tail : Path start authority mid rest out) : Path start authority curr (head ++ rest) out
  | montgomery {curr mid out : Cpu} {ops : List Instr} {head rest : List Event}
      (front : Crypto.BlsFpMul.X86_64.Replay (Image.montgomery.address start) authority curr ops head mid)
      (tail : Path start authority mid rest out) : Path start authority curr (head ++ rest) out
  | call {curr out : Cpu} {events : List Event} (site : CallSite)
      (live : curr.ms = none)
      (fetched : fetch Image.wrapper.decoder Image.wrapper.bytes (Image.wrapper.address start) curr = some (x86Op site))
      (whereAt : curr.rip = Image.wrapper.address start + BitVec.ofNat 64 site.x86Offset)
      (address : canonical ((x86Callee site start.rip)) = true)
      (grants : PermittedAccesses authority curr (x86Op site) (callEvent site curr).2.2)
      (tail : Path start authority (x86Entered site start.rip curr) events out) :
      Path start authority curr (callEvent site curr :: events) out

theorem Path.append {start curr mid out : Cpu} {a : Authority} {x y : List Event}
    (front : Path start a curr x mid) (back : Path start a mid y out) :
    Path start a curr (x ++ y) out := by
  induction front with
  | nil => exact back
  | segment image head _ ih => simpa only [List.append_assoc] using Path.segment image head (ih back)
  | modular head _ ih => simpa only [List.append_assoc] using Path.modular head (ih back)
  | montgomery head _ ih => simpa only [List.append_assoc] using Path.montgomery head (ih back)
  | call site live fetch pc target data _ ih => exact .call site live fetch pc target data (ih back)

theorem Path.rights {start curr out : Cpu} {a : Authority} {events : List Event} {scope : BorrowScope}
    (path : Path start a curr events out) (rights : ScopedAuthority scope a) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | nil => simp
  | segment _ head _ ih =>
    intro e seen
    rcases List.mem_append.mp seen with h | h
    · exact head.borrowed_accesses rights e h
    · exact ih e h
  | modular head _ ih =>
    intro e seen
    rcases List.mem_append.mp seen with h | h
    · exact head.borrowed_accesses rights e h
    · exact ih e h
  | montgomery head _ ih =>
    intro e seen
    rcases List.mem_append.mp seen with h | h
    · exact head.borrowed_accesses rights e h
    · exact ih e h
  | call site live fetched pc canonical grants tail ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | after
    · exact authorized_event rights (fun p hb => (grants.1 p hb).2)
        (fun a member p hb => (grants.2 a member p hb).2)
    · exact ih e after


structure Placed (start curr : Cpu) (a : Authority) : Prop where
  image : ∀ i : Image, loaded i.bytes (i.address start) curr
  code : ∀ i : Image, CodeAuthority i.bytes (i.address start) a

private theorem Replay.keeps_any_code {decoder : Array UInt8 → Option Instr} {bytes other : List (Array UInt8)} {base address : Val}
    {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Replay decoder bytes base a s ops events t) (entry : CodeAuthority other address a)
    (mapping : loaded other address s) : loaded other address t := by
  induction run with
  | nil => exact mapping
  | @step s t i tail events data live _ form observed grants _ ih =>
    apply ih
    obtain ⟨effect, touched, memory, _⟩ := local_memory_effect i s s.mem data form live observed (fun _ _ => rfl)
    intro j fits
    let p := address + BitVec.ofNat 64 j
    have apart : ¬effect.touches p := by
      intro changed
      obtain ⟨access, present, writes, witness⟩ := touched p changed
      have written := (grants.2 access present p witness).2
      exact entry.separate p (entry.code j fits).2 (by simpa [writes] using written)
    change UInt8.ofBitVec ((step i s).mem.read p) = _
    rw [memory, effect.frame _ _ apart]
    exact mapping j fits

private theorem modular_keeps_code {bytes other : List (Array UInt8)} {base address : Val}
    {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : ModularReplay bytes base a s ops events t) (entry : CodeAuthority other address a)
    (mapping : loaded other address s) : loaded other address t := by
  induction run with
  | nil => exact mapping
  | @step s t i tail events data live _ form observed grants _ ih =>
    apply ih
    obtain ⟨effect, touched, memory, _⟩ := Crypto.P256.ModAdd.X86_64.local_memory_effect s s.mem i data form live observed (fun _ _ => rfl)
    intro j fits
    let p := address + BitVec.ofNat 64 j
    have apart : ¬effect.touches p := by
      intro changed
      obtain ⟨access, present, writes, witness⟩ := touched p changed
      have written := (grants.2 access present p witness).2
      exact entry.separate p (entry.code j fits).2 (by simpa [writes] using written)
    change UInt8.ofBitVec ((step i s).mem.read p) = _
    rw [memory, effect.frame _ _ apart]
    exact mapping j fits

private theorem montgomery_keeps_code {other : List (Array UInt8)} {base address : Val}
    {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Crypto.BlsFpMul.X86_64.Replay base a s ops events t) (entry : CodeAuthority other address a)
    (mapping : loaded other address s) : loaded other address t := by
  induction run with
  | nil => exact mapping
  | @step s t i tail events data live _ form observed grants _ ih =>
    apply ih
    obtain ⟨effect, touched, memory, _⟩ := Crypto.Kzg.FrMul.X86_64.memory_effect i s s.mem data form live observed (fun _ _ => rfl)
    intro j fits
    let p := address + BitVec.ofNat 64 j
    have apart : ¬effect.touches p := by
      intro changed
      obtain ⟨access, present, writes, witness⟩ := touched p changed
      have written := (grants.2 access present p witness).2
      exact entry.separate p (entry.code j fits).2 (by simpa [writes] using written)
    change UInt8.ofBitVec ((step i s).mem.read p) = _
    rw [memory, effect.frame _ _ apart]
    exact mapping j fits

theorem Path.keeps_placed {start curr out : Cpu} {a : Authority} {events : List Event}
    (path : Path start a curr events out) (mapping : Placed start curr a) : Placed start out a := by
  induction path with
  | nil => exact mapping
  | segment _ head _ ih => exact ih ⟨fun image => Replay.keeps_any_code head (mapping.code image)
      (mapping.image image), mapping.code⟩
  | modular head _ ih => exact ih ⟨fun image => modular_keeps_code head (mapping.code image)
      (mapping.image image), mapping.code⟩
  | montgomery head _ ih => exact ih ⟨fun image => montgomery_keeps_code head (mapping.code image)
      (mapping.image image), mapping.code⟩
  | @call curr out events site _ _ _ _ grants _ ih =>
    apply ih
    refine ⟨?_, mapping.code⟩
    intro image j fits
    let p := image.address start + BitVec.ofNat 64 j
    let effect : MemoryEffect := .write .q (curr.regs.get .rsp - 8#64) (x86Resume site start.rip)
    have apart : ¬effect.touches p := by
      intro changed
      have allowed := (grants.2 _ (List.mem_singleton_self _) _ changed).2
      exact (mapping.code image).separate p ((mapping.code image).code j fits).2 allowed
    change UInt8.ofBitVec ((effect.apply curr.mem).read p) = _
    rw [effect.frame _ _ apart]
    exact mapping.image image j fits

private theorem Replay.segment_platform {decoder : Array UInt8 → Option Instr} {bytes : List (Array UInt8)} {base : Val}
    {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Replay decoder bytes base a s ops events t) : platformState t = platformState s := by
  induction run with
  | nil => rfl
  | @step s _ _ _ _ _ live _ form _ _ _ ih => exact ih.trans (form.platform s live)

private theorem op_platform {i : Instr} (form : Crypto.P256.ModAdd.X86_64.LocalForm i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form
  case scalar attached => exact scalar_platform_frame i s attached
  all_goals
    subst i
    simp_all [step, Cpu.stopped, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, platformState]

private theorem modular_platform {bytes : List (Array UInt8)} {base : Val}
    {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : ModularReplay bytes base a s ops events t) : platformState t = platformState s := by
  induction run with
  | nil => rfl
  | @step s _ _ _ _ _ live _ form _ _ _ ih => exact ih.trans (op_platform form s live)

theorem Path.platform {start curr out : Cpu} {a : Authority} {events : List Event}
    (run : Path start a curr events out) : platformState out = platformState curr := by
  induction run with
  | nil => rfl
  | segment _ head _ ih => exact ih.trans (Replay.segment_platform head)
  | modular head _ ih => exact ih.trans (modular_platform head)
  | montgomery head _ ih => exact ih.trans head.platform
  | call _ _ _ _ _ _ _ ih => exact ih

structure ImageBorrow (start : Cpu) (scope : BorrowScope) : Prop where
  code : ∀ (image : Image) (i : Nat), i < byteLength image.bytes →
    scope.protected (image.address start + BitVec.ofNat 64 i)

inductive ScheduledPath (start : Cpu) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledPath start a env tick s [] s
  | segment {tick : Nat} {curr mid out : Cpu} {head rest : List Event}
      (image : Image) (front : ScheduledExecution image.decoder image.bytes (image.address start) a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | modular {tick : Nat} {curr mid out : Cpu} {head rest : List Event}
      (front : ModularSchedule Image.addition.bytes (Image.addition.address start) a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | montgomery {tick : Nat} {curr mid out : Cpu} {head rest : List Event}
      (front : Crypto.BlsFpMul.X86_64.ScheduledExecution (Image.montgomery.address start) a env tick curr head mid)
      (tail : ScheduledPath start a env (tick + head.length) mid rest out) :
      ScheduledPath start a env tick curr (head ++ rest) out
  | call {tick : Nat} {curr out : Cpu} {events : List Event} (site : CallSite)
      (live : curr.ms = none)
      (fetched : fetch Image.wrapper.decoder Image.wrapper.bytes (Image.wrapper.address start) {curr with mem := env.memory tick curr} = some (x86Op site))
      (whereAt : curr.rip = Image.wrapper.address start + BitVec.ofNat 64 site.x86Offset)
      (target : canonical ((x86Callee site start.rip)) = true)
      (grants : PermittedAccesses a curr (x86Op site) (callEvent site curr).2.2)
      (tail : ScheduledPath start a env (tick + 1) (step (x86Op site) {curr with mem := env.memory tick curr}) events out) :
      ScheduledPath start a env tick curr (callEvent site curr :: events) out

set_option maxRecDepth 10000 in
theorem Path.scheduled {start s t : Cpu} {a : Authority} {events : List Event} (run : Path start a s events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ScopedAuthority scope a) (held : ImageBorrow start scope)
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, ScheduledPath start a env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @segment curr mid out ops head rest image front _ ih =>
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights (held.code image) tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .segment image scheduled after, borrowed⟩
  | @modular curr mid out ops head rest front _ ih =>
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights (held.code .addition) tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .modular scheduled after, borrowed⟩
  | @montgomery curr mid out ops head rest front _ ih =>
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights (held.code .montgomery) tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .montgomery scheduled after, borrowed⟩
  | @call curr out events site live fetched whereAt target grants _ ih =>
    let before : Cpu := {curr with mem := m}
    let incoming := env.memory tick before
    have agree : KeepsBorrowed scope curr.mem.read incoming.read := same.trans (env.keeps tick before)
    have seen := (fetch_agrees agree (held.code Image.wrapper)).trans fetched
    let effect : MemoryEffect := .write .q (curr.regs.get .rsp - 8#64) (x86Resume site start.rip)
    have afterBorrow : KeepsBorrowed scope (x86Entered site start.rip curr).mem.read (effect.apply incoming).read :=
      effect.keeps agree
    obtain ⟨final, tail, borrowed⟩ := ih (tick + 1) (effect.apply incoming) afterBorrow
    have stepped : step (x86Op site) {before with mem := incoming} =
        {x86Entered site start.rip curr with mem := effect.apply incoming} := by
      rw [call_effect site start.rip {before with mem := incoming} live whereAt target]
      rfl
    refine ⟨final, .call site live seen whereAt target grants ?_, borrowed⟩
    change ScheduledPath start a env (tick + 1) (step (x86Op site) {before with mem := incoming})
      events {out with mem := final}
    rw [stepped]
    exact tail

end Crypto.BlsFp2Mul.X86_64
