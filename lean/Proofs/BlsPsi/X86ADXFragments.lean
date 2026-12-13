import Proofs.BlsPsi.X86ADXWrapper

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (ScalarForm)
open Crypto.X86_64.FieldReplay (decodeAt)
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
  | off, op :: rest => decide (decodeAt decodeChunk x86ADXInstructions off = some op) &&
      decide (off+op.len ≤ byteLength x86ADXInstructions) && decide (off < 2^64) &&
      supported op && checkPacket (off+op.len) rest

def enter : List X86.Instr := (code.drop 0).take 12
def scan : List X86.Instr := (code.drop 12).take 24
def mask : List X86.Instr := (code.drop 36).take 3
def affine : List X86.Instr := (code.drop 39).take 3
def copyX : List X86.Instr := (code.drop 42).take 27
def negX : List X86.Instr := (code.drop 69).take 3
def mulX : List X86.Instr := (code.drop 72).take 4
def copyY : List X86.Instr := (code.drop 76).take 26
def negY : List X86.Instr := (code.drop 102).take 3
def mulY : List X86.Instr := (code.drop 105).take 4
def normalize : List X86.Instr := (code.drop 109).take 28
def selectSetup : List X86.Instr := (code.drop 137).take 4
def selectWord : List X86.Instr := (code.drop 141).take 11
def leave : List X86.Instr := (code.drop 152).take 9

theorem enter_checked : checkPacket 0 enter = true := by decide +kernel
theorem scan_checked : checkPacket 35 scan = true := by decide +kernel
theorem mask_checked : checkPacket 119 mask = true := by decide +kernel
theorem affine_checked : checkPacket 129 affine = true := by decide +kernel
theorem copyX_checked : checkPacket 142 copyX = true := by decide +kernel
theorem negX_checked : checkPacket 245 negX = true := by decide +kernel
theorem mulX_checked : checkPacket 263 mulX = true := by decide +kernel
theorem copyY_checked : checkPacket 284 copyY = true := by decide +kernel
theorem negY_checked : checkPacket 381 negY = true := by decide +kernel
theorem mulY_checked : checkPacket 402 mulY = true := by decide +kernel
theorem normalize_checked : checkPacket 425 normalize = true := by decide +kernel
theorem selectSetup_checked : checkPacket 538 selectSetup = true := by decide +kernel
theorem selectWord_checked : checkPacket 552 selectWord = true := by decide +kernel
theorem leave_checked : checkPacket 586 leave = true := by decide +kernel

end Crypto.BlsPsi.X86_64.ADX
