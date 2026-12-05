import Proofs.BlsFp2Square.X86Linked

namespace Crypto.BlsFp2Square.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte MemoryEffect byteView)
open Crypto.X86_64.FieldReplay (Replay)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFpNeg.X86_64 (local_memory_effect)

private theorem segment_frame {decoder : Array UInt8 → Option Instr} {bytes : List (Array UInt8)} {base : Val}
    {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Replay decoder bytes base a s ops events t) (p : Val) (outside : ¬ a.writable p) :
    t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t i tail events data live _ form observed grants _ ih =>
    apply ih.trans
    obtain ⟨effect, touched, memory, _⟩ := local_memory_effect i s s.mem data form live observed (fun _ _ => rfl)
    have noStore : ¬effect.touches p := by
      intro changed
      obtain ⟨access, present, writes, witness⟩ := touched p changed
      exact outside (by simpa [writes] using (grants.2 access present p witness).2)
    rw [memory, effect.frame _ _ noStore]

private theorem modular_frame {bytes : List (Array UInt8)} {base : Val}
    {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : ModularReplay bytes base a s ops events t) (p : Val) (outside : ¬ a.writable p) :
    t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t i tail events data live _ form observed grants _ ih =>
    apply ih.trans
    obtain ⟨effect, touched, memory, _⟩ := Crypto.P256.ModAdd.X86_64.local_memory_effect s s.mem i data form live observed (fun _ _ => rfl)
    have noStore : ¬effect.touches p := by
      intro changed
      obtain ⟨access, present, writes, witness⟩ := touched p changed
      exact outside (by simpa [writes] using (grants.2 access present p witness).2)
    rw [memory, effect.frame _ _ noStore]

private theorem montgomery_frame {base : Val}
    {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Crypto.BlsFpMul.X86_64.Replay base a s ops events t) (p : Val) (outside : ¬ a.writable p) :
    t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t i tail events data live _ form observed grants _ ih =>
    apply ih.trans
    obtain ⟨effect, touched, memory, _⟩ := Crypto.Kzg.FrMul.X86_64.memory_effect i s s.mem data form live observed (fun _ _ => rfl)
    have noStore : ¬effect.touches p := by
      intro changed
      obtain ⟨access, present, writes, witness⟩ := touched p changed
      exact outside (by simpa [writes] using (grants.2 access present p witness).2)
    rw [memory, effect.frame _ _ noStore]

theorem Path.keeps_unwritten {start curr out : Cpu} {a : Authority} {events : List Event}
    (path : Path start a curr events out) (p : Val) (outside : ¬ a.writable p) :
    out.mem.read p = curr.mem.read p := by
  induction path with
  | nil => rfl
  | segment _ head _ ih => exact ih.trans (segment_frame head p outside)
  | modular head _ ih => exact ih.trans (modular_frame head p outside)
  | montgomery head _ ih => exact ih.trans (montgomery_frame head p outside)
  | @call curr out events site _ _ _ _ grants _ ih =>
    apply ih.trans
    let effect : MemoryEffect := .write .q (curr.regs.get .rsp - 8#64) (x86Resume site start.rip)
    have apart : ¬effect.touches p := by
      intro touched
      exact outside (grants.2 _ (List.mem_singleton_self _) _ touched).2
    exact effect.frame curr.mem p apart

theorem Path.outer_frame {start curr out : Cpu} {a : Authority} {events : List Event} {scope : BorrowScope}
    (path : Path start a curr events out) (scopes : ScopedAuthority scope a)
    (p : Val) (outside : ¬ scope.exclusive p) :
    (byteView out.mem).cells p = (byteView curr.mem).cells p := by
  have same := path.keeps_unwritten p (fun h => outside (scopes.write p h))
  simp only [byteView, Arm64.Memory.ofFn, same]

end Crypto.BlsFp2Square.X86_64
