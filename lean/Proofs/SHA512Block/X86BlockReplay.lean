import Models.SHA512BlocksImage
import Proofs.SHA512Block.X86CompressionInput
import Proofs.X86_64.FieldReplay

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64 (ScalarLeaf ScalarForm Event)
open Crypto.X86_64.FieldReplay (Replay fetch_loaded loaded)

def blockImage := Crypto.SHA512Blocks.Image.X86_64

private def form : (op : Op) → Option {shape : ScalarForm // op = shape.op}
  | .mov sz dst src => some ⟨.mov sz dst src, rfl⟩
  | .lea sz dst src => some ⟨.lea sz dst src, rfl⟩
  | .push .q (.reg src false) => some ⟨.push src, rfl⟩
  | .pop .q (.reg dst false) => some ⟨.pop dst, rfl⟩
  | .bin k sz dst src => some ⟨.bin k sz dst src, rfl⟩
  | .un .inc sz dst => some ⟨.count true sz dst, rfl⟩
  | .un .dec sz dst => some ⟨.count false sz dst, rfl⟩
  | .rot .ror sz dst (.imm8 n) => some ⟨.ror sz dst n, rfl⟩
  | .shift .shl sz dst (.imm8 n) => some ⟨.shl sz dst n, rfl⟩
  | .shift .shr sz dst (.imm8 n) => some ⟨.shr sz dst n, rfl⟩
  | .bswap sz dst => some ⟨.bswap sz dst, rfl⟩
  | .jmp (.rel d) => some ⟨.jump d, rfl⟩
  | .jcc cc d => some ⟨.branch cc d, rfl⟩
  | .ret => some ⟨.ret, rfl⟩
  | _ => none

set_option maxRecDepth 8192 in
theorem blockForms_checked : blockImage.all (fun parcel =>
    (decodeChunk parcel).any (fun i => (form i.op).isSome)) = true := by decide +kernel

private theorem blockForm (parcel : Array UInt8) (inside : parcel ∈ blockImage)
    (i : Instr) (decoded : decodeChunk parcel = some i) : LocalForm i := by
  have one := List.all_eq_true.mp blockForms_checked parcel inside
  simp only [decoded, Option.any_some, Option.isSome_iff_exists] at one
  obtain ⟨⟨shape, sound⟩, _⟩ := one
  exact .scalar ⟨shape, sound⟩

abbrev BlockReplay (base : Val) (authority : Authority) := Replay decodeChunk blockImage base authority

def BlockPhase (base : Val) (authority : Authority) (s out : Cpu) : Prop :=
  ∃ code events, BlockReplay base authority s code events out

theorem BlockReplay.append {base : Val} {authority : Authority} {s t out : Cpu}
    {front back : List Instr} {e f : List Event}
    (first : BlockReplay base authority s front e t) (last : BlockReplay base authority t back f out) :
    BlockReplay base authority s (front ++ back) (e ++ f) out := by
  induction first with
  | nil => exact last
  | step awake fetch form reads rights _ ih =>
    exact .step awake fetch form reads rights (ih last)

theorem BlockPhase.trans {base : Val} {authority : Authority} {s t out : Cpu}
    (first : BlockPhase base authority s t) (last : BlockPhase base authority t out) :
    BlockPhase base authority s out := by
  obtain ⟨a, es, left⟩ := first
  obtain ⟨b, fs, right⟩ := last
  exact ⟨a ++ b, es ++ fs, BlockReplay.append left right⟩

structure ParcelPlacement (base : Val) (authority : Authority) (s : Cpu) (i : Instr) where
  off : Nat
  fits : off < 2^64
  site : s.rip = base + BitVec.ofNat 64 off
  instruction : Crypto.X86_64.FieldReplay.decodeAt decodeChunk blockImage off = some i
  live : s.ms = none
  code : loaded blockImage base s
  parcel : Array UInt8
  inside : parcel ∈ blockImage
  parsed : decodeChunk parcel = some i
  data : List DataAccess
  addresses : localAccesses s i = some data
  grants : PermittedAccesses authority s i data

inductive FragmentPlacement (base : Val) (authority : Authority) : Cpu → List Instr → Prop where
  | nil (s : Cpu) : FragmentPlacement base authority s []
  | next {s : Cpu} {i : Instr} {tail : List Instr}
      (one : ParcelPlacement base authority s i)
      (remain : FragmentPlacement base authority (step i s) tail) :
      FragmentPlacement base authority s (i :: tail)

theorem fragment_replays {base : Val} {authority : Authority} {s : Cpu} {code : List Instr}
    (place : FragmentPlacement base authority s code) :
    ∃ events, BlockReplay base authority s code events (run code s) := by
  induction place with
  | nil s => exact ⟨[], .nil s⟩
  | @next s instr tail one rest ih =>
    obtain ⟨after, suffix⟩ := ih
    have form := blockForm one.parcel one.inside instr one.parsed
    have fetched := fetch_loaded one.code one.site one.fits one.instruction
    exact ⟨(s.rip, instr, one.data) :: after, .step one.live fetched form one.addresses one.grants suffix⟩

theorem BlockPhase.fragment {base : Val} {authority : Authority} {s : Cpu} {code : List Instr}
    (place : FragmentPlacement base authority s code) :
    BlockPhase base authority s (run code s) := by
  obtain ⟨events, ran⟩ := fragment_replays place
  exact ⟨code, events, ran⟩

end Crypto.SHA512Block.X86_64
