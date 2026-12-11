import Proofs.BlsFp6NegStandard.X86Entry
import Proofs.BlsFp2NegStandard.X86Replay
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.BlsFp6NegStandard.X86_64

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
  | wrapper
  | quadratic
  | coefficient

def Image.decoder : Image → Array UInt8 → Option Instr
  | .wrapper | .quadratic => Crypto.P256.ModAdd.X86_64.decodeChunk
  | .coefficient => Crypto.BlsFpNeg.X86_64.Standard.decodeChunk

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86Instructions
  | .quadratic => Crypto.BlsFp2NegStandard.x86Instructions
  | .coefficient => Crypto.BlsFpNeg.StandardImage.x86Instructions

def Image.address (s : Cpu) : Image → Val
  | .wrapper => s.rip
  | .quadratic => calleeAddr s.rip
  | .coefficient => Crypto.BlsFp2NegStandard.X86_64.calleeAddr (calleeAddr s.rip)

inductive CallSite where
  | outer (lane : Fin 3)
  | inner (upper : Bool)

def CallSite.image : CallSite → Image
  | .outer _ => .wrapper
  | .inner _ => .quadratic

def CallSite.code : CallSite → Instr
  | .outer lane => callInstruction lane
  | .inner upper => Crypto.BlsFp2NegStandard.X86_64.callInstruction upper

def CallSite.siteOffset : CallSite → Nat
  | .outer lane => callOffset lane
  | .inner upper => Crypto.BlsFp2NegStandard.X86_64.callOffset upper

def CallSite.link (start : Cpu) : CallSite → Val
  | .outer lane => resume start.rip lane
  | .inner upper => Crypto.BlsFp2NegStandard.X86_64.resume (calleeAddr start.rip) upper

def CallSite.target (start : Cpu) : CallSite → Val
  | .outer _ => calleeAddr start.rip
  | .inner _ => Crypto.BlsFp2NegStandard.X86_64.calleeAddr (calleeAddr start.rip)

def CallSite.entered (site : CallSite) (start curr : Cpu) : Cpu :=
  { curr with
    regs := curr.regs.set .rsp (curr.regs.get .rsp - 8#64)
    mem := curr.mem.writeSize .q (curr.regs.get .rsp - 8#64) (site.link start)
    rip := site.target start }

def callEvent (site : CallSite) (s : Cpu) : Event :=
  (s.rip, site.code, [⟨true, s.regs.get .rsp - 8#64, 8⟩])

theorem call_cert (site : CallSite) :
    decodeAt site.image.decoder site.image.bytes site.siteOffset = some site.code ∧ site.siteOffset < 2 ^ 64 := by
  cases site with
  | outer lane => fin_cases lane <;> decide +kernel
  | inner upper => exact Crypto.BlsFp2NegStandard.X86_64.call_cert upper

private theorem call_step (site : CallSite) (start curr : Cpu) (live : curr.ms = none)
    (pc : curr.rip = site.image.address start + BitVec.ofNat 64 site.siteOffset)
    (address : canonical (site.target start) = true) :
    step site.code curr = site.entered start curr := by
  cases site with
  | outer lane => exact call_effect start.rip lane curr live pc address
  | inner upper =>
    exact Crypto.BlsFp2NegStandard.X86_64.call_effect (calleeAddr start.rip) upper curr live pc address

inductive Path (start : Cpu) (authority : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Path start authority s [] s
  | segment {curr mid out : Cpu} {ops : List Instr} {head rest : List Event}
      (image : Image) (front : Replay image.decoder image.bytes (image.address start) authority curr ops head mid)
      (tail : Path start authority mid rest out) : Path start authority curr (head ++ rest) out
  | call {curr out : Cpu} {events : List Event} (site : CallSite)
      (live : curr.ms = none)
      (fetched : fetch site.image.decoder site.image.bytes (site.image.address start) curr = some site.code)
      (whereAt : curr.rip = site.image.address start + BitVec.ofNat 64 site.siteOffset)
      (address : canonical (site.target start) = true)
      (grants : PermittedAccesses authority curr site.code (callEvent site curr).2.2)
      (tail : Path start authority (site.entered start curr) events out) :
      Path start authority curr (callEvent site curr :: events) out

theorem Path.append {start curr mid out : Cpu} {a : Authority} {x y : List Event}
    (front : Path start a curr x mid) (back : Path start a mid y out) :
    Path start a curr (x ++ y) out := by
  induction front with
  | nil => exact back
  | segment image head _ ih => simpa only [List.append_assoc] using Path.segment image head (ih back)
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

theorem Path.keeps_placed {start curr out : Cpu} {a : Authority} {events : List Event}
    (path : Path start a curr events out) (mapping : Placed start curr a) : Placed start out a := by
  induction path with
  | nil => exact mapping
  | segment _ head _ ih => exact ih ⟨fun image => Replay.keeps_any_code head (mapping.code image)
      (mapping.image image), mapping.code⟩
  | @call curr out events site _ _ _ _ grants _ ih =>
    apply ih
    refine ⟨?_, mapping.code⟩
    intro image j fits
    let p := image.address start + BitVec.ofNat 64 j
    let effect : MemoryEffect := .write .q (curr.regs.get .rsp - 8#64) (site.link start)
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

theorem Path.platform {start curr out : Cpu} {a : Authority} {events : List Event}
    (run : Path start a curr events out) : platformState out = platformState curr := by
  induction run with
  | nil => rfl
  | segment _ head _ ih => exact ih.trans (Replay.segment_platform head)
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
  | call {tick : Nat} {curr out : Cpu} {events : List Event} (site : CallSite)
      (live : curr.ms = none)
      (fetched : fetch site.image.decoder site.image.bytes (site.image.address start) {curr with mem := env.memory tick curr} = some site.code)
      (whereAt : curr.rip = site.image.address start + BitVec.ofNat 64 site.siteOffset)
      (target : canonical (site.target start) = true)
      (grants : PermittedAccesses a curr site.code (callEvent site curr).2.2)
      (tail : ScheduledPath start a env (tick + 1) (step site.code {curr with mem := env.memory tick curr}) events out) :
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
  | @call curr out events site live fetched whereAt target grants _ ih =>
    let before : Cpu := {curr with mem := m}
    let incoming := env.memory tick before
    have agree : KeepsBorrowed scope curr.mem.read incoming.read := same.trans (env.keeps tick before)
    have seen := (fetch_agrees agree (held.code site.image)).trans fetched
    let effect : MemoryEffect := .write .q (curr.regs.get .rsp - 8#64) (site.link start)
    have afterBorrow : KeepsBorrowed scope (site.entered start curr).mem.read (effect.apply incoming).read :=
      effect.keeps agree
    obtain ⟨final, tail, borrowed⟩ := ih (tick + 1) (effect.apply incoming) afterBorrow
    have stepped : step site.code {before with mem := incoming} =
        {site.entered start curr with mem := effect.apply incoming} := by
      rw [call_step site start {before with mem := incoming} live whereAt target]
      rfl
    refine ⟨final, .call site live seen whereAt target grants ?_, borrowed⟩
    change ScheduledPath start a env (tick + 1) (step site.code {before with mem := incoming})
      events {out with mem := final}
    rw [stepped]
    exact tail

private def childImage : Crypto.BlsFp2NegStandard.X86_64.Image → Image
  | .wrapper => .quadratic
  | .coefficient => .coefficient

private theorem child_bytes (image : Crypto.BlsFp2NegStandard.X86_64.Image) :
    (childImage image).bytes = image.bytes := by cases image <;> rfl

private theorem child_decoder (image : Crypto.BlsFp2NegStandard.X86_64.Image) :
    (childImage image).decoder = image.decoder := by cases image <;> rfl

private theorem child_address (start child : Cpu) (target : child.rip = calleeAddr start.rip)
    (image : Crypto.BlsFp2NegStandard.X86_64.Image) :
    (childImage image).address start = image.address child := by
  cases image <;> simp [childImage, Image.address, Crypto.BlsFp2NegStandard.X86_64.Image.address, target]

theorem Placed.for_child {start child curr : Cpu} {a : Authority}
    (placement : Placed start curr a) (target : child.rip = calleeAddr start.rip) :
    Crypto.BlsFp2NegStandard.X86_64.Placed child curr a := by
  constructor
  · intro image
    simpa only [child_bytes, child_address start child target image] using placement.image (childImage image)
  · intro image
    simpa only [child_bytes, child_address start child target image] using placement.code (childImage image)

theorem Path.child {start child curr out : Cpu} {a : Authority} {events : List Event}
    (target : child.rip = calleeAddr start.rip)
    (nested : Crypto.BlsFp2NegStandard.X86_64.Path child a curr events out) : Path start a curr events out := by
  induction nested with
  | nil => exact .nil _
  | segment image front _ ih =>
    exact .segment (childImage image)
      (by simpa only [child_decoder, child_bytes, child_address start child target image] using front) ih
  | @call curr out events upper live fetch pc canonical grants rest ih =>
    have stable : (CallSite.inner upper).entered start curr =
        Crypto.BlsFp2NegStandard.X86_64.called child.rip upper curr := by
      rw [target]
      rfl
    exact .call (.inner upper) live (by simpa only [target] using fetch)
      (by simpa only [target] using pc) (by simpa only [target] using canonical) grants (stable.symm ▸ ih)

end Crypto.BlsFp6NegStandard.X86_64
