import Proofs.BlsFpPow.X86StandardTablePointers

namespace Crypto.BlsFpPow.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (Event platformState)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFpNeg (Words modulus)

private theorem baseline_unwritable {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Event} (run : Crypto.BlsFpMul.X86_64.StandardCall.Replay base a s ops events t)
    (p : Val) (unwritable : ¬a.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s out i ops events data live _ form seen grants _ ih =>
    obtain ⟨effect, touch, mem, _⟩ :=
      Crypto.Kzg.FrMul.X86_64.memory_effect i s s.mem data form live seen (fun _ _ => rfl)
    have untouched : ¬effect.touches p := by
      intro used
      obtain ⟨access, present, writes, within⟩ := touch p used
      exact unwritable (by simpa [writes] using (grants.2 access present p within).2)
    exact ih.trans (by rw [mem]; exact effect.frame _ _ untouched)

private theorem adx_unwritable {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Event} (run : Crypto.BlsFpMul.X86_64.ADX.Replay base a s ops events t)
    (p : Val) (unwritable : ¬a.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s out i ops events data live _ form seen grants _ ih =>
    obtain ⟨effect, touch, mem, _⟩ :=
      Crypto.BlsFpMul.X86_64.ADX.memory_effect i s s.mem data form live seen (fun _ _ => rfl)
    have untouched : ¬effect.touches p := by
      intro used
      obtain ⟨access, present, writes, within⟩ := touch p used
      exact unwritable (by simpa [writes] using (grants.2 access present p within).2)
    exact ih.trans (by rw [mem]; exact effect.frame _ _ untouched)

theorem Native.keeps_unwritable {accelerated : Bool} {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (run : Native accelerated base a s events t) (p : Val) (unwritable : ¬a.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | done => rfl
  | wrapper front _ ih => exact (ih unwritable).trans (front.keeps_unwritable p unwritable)
  | baseline front _ ih => exact (ih unwritable).trans (baseline_unwritable front p unwritable)
  | accelerated front _ ih => exact (ih unwritable).trans (adx_unwritable front p unwritable)

theorem Native.keeps_code {accelerated : Bool} {base address : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (run : Native accelerated base a s events t) {bytes : List (Array UInt8)}
    (rights : CodeAuthority bytes address a) (code : loaded bytes address s) : loaded bytes address t := by
  intro j valid
  have forbidden := rights.separate _ (rights.code j valid).2
  exact (congrArg UInt8.ofBitVec (run.keeps_unwritable _ forbidden)).trans (code j valid)

end Crypto.BlsFpPow.X86_64.Standard
