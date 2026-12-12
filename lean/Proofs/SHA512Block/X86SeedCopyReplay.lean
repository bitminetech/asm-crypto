import Proofs.SHA512Block.X86SeedCopyPrefix
import Proofs.Poly1305.X86Fragments

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64 (Event ScalarForm)
open Crypto.X86_64.FieldReplay (Replay decodeAt fetch_loaded loaded)

def updateImage := Crypto.SHA512SeedImage.X86_64.update

def seedForm (op : Op) : Option {shape : ScalarForm // op = shape.op} :=
  match op with
  | .un .dec width dst => some ⟨.count false width dst, rfl⟩
  | .shift .shl width dst (.imm8 n) => some ⟨.shl width dst n, rfl⟩
  | .bswap width dst => some ⟨.bswap width dst, rfl⟩
  | .rot .ror width dst (.imm8 n) => some ⟨.ror width dst n, rfl⟩
  | rest => Crypto.Poly1305.X86_64.scalarShape rest

abbrev MachineSeedReplay (decoder : Array UInt8 → Option Instr) (image : List (Array UInt8)) (base : Val) (authority : Authority) := Replay decoder image base authority

def MachineSeedPath (decoder : Array UInt8 → Option Instr) (image : List (Array UInt8)) (base : Val) (authority : Authority) (s out : Cpu) : Prop :=
  ∃ code events, MachineSeedReplay decoder image base authority s code events out

theorem MachineSeedPath.trans {decoder : Array UInt8 → Option Instr} {image : List (Array UInt8)} {base : Val} {authority : Authority} {s t out : Cpu}
    (first : MachineSeedPath decoder image base authority s t) (last : MachineSeedPath decoder image base authority t out) :
    MachineSeedPath decoder image base authority s out := by
  obtain ⟨a, es, left⟩ := first
  obtain ⟨b, fs, right⟩ := last
  have append {u v w : Cpu} {front suffix : List Instr} {e f : List Event}
      (p : MachineSeedReplay decoder image base authority u front e v) (q : MachineSeedReplay decoder image base authority v suffix f w) :
      MachineSeedReplay decoder image base authority u (front ++ suffix) (e ++ f) w := by
    induction p with
    | nil => exact q
    | step live fetch form reads rights _ ih => exact .step live fetch form reads rights (ih q)
  exact ⟨a ++ b, es ++ fs, append left right⟩

structure MachineSeedParcel (decoder : Array UInt8 → Option Instr) (image : List (Array UInt8)) (base : Val) (authority : Authority) (s : Cpu) (i : Instr) where
  off : Nat
  fits : off < 2^64
  site : s.rip = base + BitVec.ofNat 64 off
  instruction : decodeAt decoder image off = some i
  live : s.ms = none
  code : loaded image base s
  allowedForm : (seedForm i.op).isSome = true
  data : List DataAccess
  reads : localAccesses s i = some data
  grants : PermittedAccesses authority s i data

inductive MachineSeedAccess (decoder : Array UInt8 → Option Instr) (image : List (Array UInt8)) (base : Val) (authority : Authority) : Cpu → List Instr → Prop where
  | nil (s) : MachineSeedAccess decoder image base authority s []
  | next {s : Cpu} {i : Instr} {tail : List Instr} (head : MachineSeedParcel decoder image base authority s i)
      (rest : MachineSeedAccess decoder image base authority (step i s) tail) : MachineSeedAccess decoder image base authority s (i :: tail)

theorem MachineSeedAccess.replay {decoder : Array UInt8 → Option Instr} {image : List (Array UInt8)} {base : Val} {authority : Authority} {s : Cpu} {code : List Instr}
    (place : MachineSeedAccess decoder image base authority s code) :
    ∃ events, MachineSeedReplay decoder image base authority s code events (run code s) := by
  induction place with
  | nil s => exact ⟨[], .nil s⟩
  | @next s instr tail one rest ih =>
    obtain ⟨after, suffix⟩ := ih
    obtain ⟨⟨shape, proof⟩, _⟩ := Option.isSome_iff_exists.mp one.allowedForm
    have form : LocalForm instr := .scalar ⟨shape, proof⟩
    have fetch := fetch_loaded one.code one.site one.fits one.instruction
    exact ⟨(s.rip, instr, one.data) :: after, .step one.live fetch form one.reads one.grants suffix⟩

theorem MachineSeedPath.fragment {decoder : Array UInt8 → Option Instr} {image : List (Array UInt8)} {base : Val} {authority : Authority} {s : Cpu} {code : List Instr}
    (place : MachineSeedAccess decoder image base authority s code) : MachineSeedPath decoder image base authority s (run code s) := by
  obtain ⟨events, replay⟩ := place.replay
  exact ⟨code, events, replay⟩

abbrev SeedPath := MachineSeedPath seedDecode
abbrev SeedAccess := MachineSeedAccess seedDecode

theorem SeedPath.fragment {image : List (Array UInt8)} {base : Val} {authority : Authority} {s : Cpu} {code : List Instr}
    (place : SeedAccess image base authority s code) : SeedPath image base authority s (run code s) :=
  MachineSeedPath.fragment place

theorem SeedPath.trans {image : List (Array UInt8)} {base : Val} {authority : Authority} {s t out : Cpu}
    (first : SeedPath image base authority s t) (last : SeedPath image base authority t out) :
    SeedPath image base authority s out := MachineSeedPath.trans first last

abbrev UpdatePath := SeedPath updateImage
abbrev UpdateAccess := SeedAccess updateImage

structure SeedCopyPlacement (base : Val) (authority : Authority) (s : Cpu) : Prop where
  guard : ∀ i ≤ 32, UpdateAccess base authority (seedCopyPrefix s i) updateCopyTest
  data : ∀ i < 32, UpdateAccess base authority (copyTested (seedCopyPrefix s i)) updateCopyData
  back : ∀ i < 32, UpdateAccess base authority (copyDataMoved (seedCopyPrefix s i)) [updateCopyJump]

set_option maxRecDepth 8192 in
theorem seedCopyPrefix_replays (base : Val) (authority : Authority) (s : Cpu)
    (placement : SeedCopyPlacement base authority s) (n : Nat) (bound : n ≤ 32) :
    UpdatePath base authority s (seedCopyPrefix s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil _⟩
  | succ n ih =>
    have before := ih (by omega)
    have guard := SeedPath.fragment (placement.guard n (by omega))
    have copy := SeedPath.fragment (placement.data n (by omega))
    have jump := SeedPath.fragment (placement.back n (by omega))
    exact before.trans (guard.trans (copy.trans jump))

theorem seedCopyDone_replays (base : Val) (authority : Authority) (s : Cpu)
    (placement : SeedCopyPlacement base authority s) :
    UpdatePath base authority s (seedCopyDone s) :=
  (seedCopyPrefix_replays base authority s placement 32 (by decide)).trans
    (SeedPath.fragment (placement.guard 32 (by decide)))

end Crypto.SHA512Block.X86_64
