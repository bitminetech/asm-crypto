import Proofs.BlsFp2NegLegacy.X86Return
import Proofs.BlsFpNeg.X86StandardEntryPath
import Proofs.BlsFpNeg.X86Equal
import Proofs.ModularAdd.X86Replay
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.BlsFp2NegLegacy.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event Environment ReportedAccess MemoryEffect platformState scalar_platform_frame)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event returnCode)
open Crypto.P256.ModAdd.X86_64 (checkFragment)
open Crypto.X86_64.FieldReplay (Replay ScheduledExecution loaded fetch decodeAt fetch_loaded fetch_agrees)
open Crypto.BlsFpNeg.X86_64 (local_memory_effect LocalForm)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def wrapper (adx : Bool) := if adx then x86ShaInstructions else x86Instructions
def callOffset (high : Bool) : Nat := if high then 224 else 119
def callInstruction (adx high : Bool) := call (delta adx) (site high)
def called (adx : Bool) (base : Val) (high : Bool) (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
          mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume high base)
          rip := callee adx base}

theorem call_effect (adx : Bool) (base : Val) (high : Bool) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (callOffset high))
    (target : canonical (callee adx base) = true) :
    step (callInstruction adx high) s = called adx base high s := by
  have dest : s.rip + 5#64 + BitVec.ofInt 64 (delta adx - site high - 5) = callee adx base := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    cases high <;> cases adx <;> rfl
  have resumed : s.rip + 5#64 = resume high base := by
    rw [pc, BitVec.add_assoc]
    cases high <;> rfl
  rw [callInstruction, call, step_call_rel _ live (by rw [dest]; exact target), called, dest, resumed]
  rfl

inductive Image where
  | wrapper
  | coefficient

def Image.decoder : Image → Array UInt8 → Option Instr
  | .wrapper => Crypto.P256.ModAdd.X86_64.decodeChunk
  | .coefficient => Crypto.BlsFpNeg.X86_64.Standard.decodeChunk

variable (adx : Bool)

def Image.bytes (adx : Bool) : Image → List (Array UInt8)
  | .wrapper => Crypto.BlsFp2NegLegacy.X86_64.wrapper adx
  | .coefficient => Crypto.BlsFpNeg.StandardImage.x86Instructions

def Image.address (adx : Bool) (s : Cpu) : Image → Val
  | .wrapper => s.rip
  | .coefficient => callee adx s.rip

def callEvent (adx : Bool) (high : Bool) (s : Cpu) : Event :=
  (s.rip, callInstruction adx high, [⟨true, s.regs.get .rsp - 8#64, 8⟩])

theorem fragment_checks :
    checkFragment (wrapper adx) 0 enter = true ∧
    checkFragment (wrapper adx) 20 (prepare false) = true ∧
    checkFragment (wrapper adx) 124 (prepare true) = true ∧
    checkFragment (wrapper adx) 229 (returnCode 56#64 4) = true := by
  cases adx <;> decide +kernel

theorem call_cert (high : Bool) :
    decodeAt Image.wrapper.decoder (wrapper adx) (callOffset high) = some (callInstruction adx high) ∧ callOffset high < 2 ^ 64 := by
  cases adx <;> cases high <;> decide +kernel

inductive Path (adx : Bool) (start : Cpu) (authority : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Path adx start authority s [] s
  | segment {curr mid out : Cpu} {ops : List Instr} {head rest : List Event}
      (image : Image) (front : Replay image.decoder (Image.bytes adx image) (Image.address adx start image) authority curr ops head mid)
      (tail : Path adx start authority mid rest out) : Path adx start authority curr (head ++ rest) out
  | call {curr out : Cpu} {events : List Event} (high : Bool)
      (live : curr.ms = none)
      (fetched : fetch Image.wrapper.decoder (wrapper adx) start.rip curr = some (callInstruction adx high))
      (whereAt : curr.rip = start.rip + BitVec.ofNat 64 (callOffset high))
      (address : canonical (callee adx start.rip) = true)
      (grants : PermittedAccesses authority curr (callInstruction adx high) (callEvent adx high curr).2.2)
      (tail : Path adx start authority (called adx start.rip high curr) events out) :
      Path adx start authority curr (callEvent adx high curr :: events) out

variable {adx : Bool}

theorem Path.append {start curr mid out : Cpu} {a : Authority} {x y : List Event}
    (front : Path adx start a curr x mid) (back : Path adx start a mid y out) :
    Path adx start a curr (x ++ y) out := by
  induction front with
  | nil => exact back
  | segment image head _ ih => simpa only [List.append_assoc] using Path.segment image head (ih back)
  | call high live fetch pc target data _ ih => exact .call high live fetch pc target data (ih back)

theorem Path.rights {start curr out : Cpu} {a : Authority} {events : List Event} {scope : BorrowScope}
    (path : Path adx start a curr events out) (rights : ScopedAuthority scope a) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | nil => simp
  | segment _ head _ ih =>
    intro e seen
    rcases List.mem_append.mp seen with h | h
    · exact head.borrowed_accesses rights e h
    · exact ih e h
  | call high live fetched pc canonical grants tail ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | after
    · exact authorized_event rights (fun p hb => (grants.1 p hb).2)
        (fun a member p hb => (grants.2 a member p hb).2)
    · exact ih e after


structure Placed (adx : Bool) (start curr : Cpu) (a : Authority) : Prop where
  image : ∀ i : Image, loaded (Image.bytes adx i) (Image.address adx start i) curr
  code : ∀ i : Image, CodeAuthority (Image.bytes adx i) (Image.address adx start i) a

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
    (path : Path adx start a curr events out) (mapping : Placed adx start curr a) : Placed adx start out a := by
  induction path with
  | nil => exact mapping
  | segment _ head _ ih => exact ih ⟨fun image => Replay.keeps_any_code head (mapping.code image)
      (mapping.image image), mapping.code⟩
  | @call curr out events high _ _ _ _ grants _ ih =>
    apply ih
    refine ⟨?_, mapping.code⟩
    intro image j fits
    let p := Image.address adx start image + BitVec.ofNat 64 j
    let effect : MemoryEffect := .write .q (curr.regs.get .rsp - 8#64) (resume high start.rip)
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
    (run : Path adx start a curr events out) : platformState out = platformState curr := by
  induction run with
  | nil => rfl
  | segment _ head _ ih => exact ih.trans (Replay.segment_platform head)
  | call _ _ _ _ _ _ _ ih => exact ih

structure ImageBorrow (adx : Bool) (start : Cpu) (scope : BorrowScope) : Prop where
  code : ∀ (image : Image) (i : Nat), i < byteLength (Image.bytes adx image) →
    scope.protected (Image.address adx start image + BitVec.ofNat 64 i)

inductive ScheduledPath (adx : Bool) (start : Cpu) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledPath adx start a env tick s [] s
  | segment {tick : Nat} {curr mid out : Cpu} {head rest : List Event}
      (image : Image) (front : ScheduledExecution image.decoder (Image.bytes adx image) (Image.address adx start image) a env tick curr head mid)
      (tail : ScheduledPath adx start a env (tick + head.length) mid rest out) :
      ScheduledPath adx start a env tick curr (head ++ rest) out
  | call {tick : Nat} {curr out : Cpu} {events : List Event} (high : Bool)
      (live : curr.ms = none)
      (fetched : fetch Image.wrapper.decoder (wrapper adx) start.rip {curr with mem := env.memory tick curr} = some (callInstruction adx high))
      (whereAt : curr.rip = start.rip + BitVec.ofNat 64 (callOffset high))
      (target : canonical (callee adx start.rip) = true)
      (grants : PermittedAccesses a curr (callInstruction adx high) (callEvent adx high curr).2.2)
      (tail : ScheduledPath adx start a env (tick + 1) (step (callInstruction adx high) {curr with mem := env.memory tick curr}) events out) :
      ScheduledPath adx start a env tick curr (callEvent adx high curr :: events) out

set_option maxRecDepth 10000 in
theorem Path.scheduled {start s t : Cpu} {a : Authority} {events : List Event} (run : Path adx start a s events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ScopedAuthority scope a) (held : ImageBorrow adx start scope)
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, ScheduledPath adx start a env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @segment curr mid out ops head rest image front _ ih =>
    obtain ⟨mem, scheduled, keeps⟩ := front.scheduled env rights (held.code image) tick m same
    obtain ⟨final, after, borrowed⟩ := ih (tick + head.length) mem keeps
    exact ⟨final, .segment image scheduled after, borrowed⟩
  | @call curr out events high live fetched whereAt target grants _ ih =>
    let before : Cpu := {curr with mem := m}
    let incoming := env.memory tick before
    have agree : KeepsBorrowed scope curr.mem.read incoming.read := same.trans (env.keeps tick before)
    have seen := (fetch_agrees agree (held.code .wrapper)).trans fetched
    let effect : MemoryEffect := .write .q (curr.regs.get .rsp - 8#64) (resume high start.rip)
    have afterBorrow : KeepsBorrowed scope (called adx start.rip high curr).mem.read (effect.apply incoming).read :=
      effect.keeps agree
    obtain ⟨final, tail, borrowed⟩ := ih (tick + 1) (effect.apply incoming) afterBorrow
    have stepped : step (callInstruction adx high) {before with mem := incoming} =
        {called adx start.rip high curr with mem := effect.apply incoming} := by
      rw [call_effect adx start.rip high {before with mem := incoming} live whereAt target]
      rfl
    refine ⟨final, .call high live seen whereAt target grants ?_, borrowed⟩
    change ScheduledPath adx start a env (tick + 1) (step (callInstruction adx high) {before with mem := incoming})
      events {out with mem := final}
    rw [stepped]
    exact tail

end Crypto.BlsFp2NegLegacy.X86_64
