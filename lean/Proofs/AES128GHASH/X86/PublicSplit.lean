import Proofs.AES128GHASH.X86.PublicFragments

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (copyByte copySteps copyByte_step copyByte_empty)

theorem Replay.split {base : Val} {auth : Authority} {s out : Cpu}
    {front back : List Instr} {events : List Event}
    (path : Replay base auth s (front ++ back) events out) :
    ∃ first last, events = first ++ last ∧
      Replay base auth s front first (execute front s) ∧
      Replay base auth (execute front s) back last out := by
  induction front generalizing s events with
  | nil => exact ⟨[], events, rfl, .nil _, path⟩
  | cons i rest ih =>
    cases path with
    | step live dir fetched shape seen allowed later =>
      obtain ⟨first, last, joined, before, after⟩ := ih later
      exact ⟨_, last, by rw [joined]; rfl, .step live dir fetched shape seen allowed before, after⟩


end AES128GHASH.X86_64
