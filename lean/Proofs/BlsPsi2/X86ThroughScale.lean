import Proofs.BlsPsi2.X86ScaleAdmission
import Proofs.BlsFp2MulFp.X86Trace

namespace Crypto.BlsPsi2.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def scaleCall {base : Val} {c : Invocation base} {s : Cpu}
    (prior : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s) :=
  scale_invocation (scale_setup prior).2 (scale_values prior (scale_setup prior).2)

theorem scale_run {base : Val} {c : Invocation base} {s : Cpu}
    (prior : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s) :
    ∃ events,
      Crypto.BlsFp2MulFp.X86_64.Path (scaleCall prior).cpu (scaleCall prior).authority
        (scaleCPU base s) events (Crypto.BlsFp2MulFp.X86_64.complete (scaleCPU base s)) ∧
      Crypto.BlsFp2MulFp.X86_64.NativeResult (scaleCall prior) (Crypto.BlsFp2MulFp.X86_64.complete (scaleCPU base s)) ∧
      Crypto.BlsFp2MulFp.X86_64.CallObservation (scaleCPU base s) (scaleCall prior).authority events :=
  Crypto.BlsFp2MulFp.X86_64.full_execution (scaleCall prior)

private theorem scale_scope_included {base : Val} {c : Invocation base} {s t : Cpu} (e : ScaleEntry c s t) (p : Val) :
    (Crypto.BlsFp2MulFp.X86_64.parameters t).protected p → (scope base c.cpu).protected p := by
  let geo := scale_geometry e
  let win := scale_windows c
  intro h
  rcases h with (⟨i,text⟩ | literal | link | ⟨src | scalar,_⟩) | dst | stack
  · exact .inl (.inl ⟨.scale i,scale_code_region e i ▸ text⟩)
  · exact .inl (.inr (.inl (.inr (.inr (.inl (geo.pool ▸ literal))))))
  · exact .inr (.inr (callSlot_inside c p (geo.link ▸ link)))
  · exact .inr (.inr (scratch_inside c p (win.sourceInside p (geo.input ▸ src))))
  · exact .inl (.inr (.inl (.inl (geo.scalar ▸ scalar))))
  · exact .inr (.inl (win.outputInside p (geo.output ▸ dst)))
  · exact .inr (.inr (scaleFrame_inside c p (geo.stack ▸ stack)))

theorem scale_under_parent {base : Val} {c : Invocation base} {s : Cpu}
    (prior : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s) :
    ScopedAuthority (scope base c.cpu) (scaleCall prior).authority := by
  have e := (scale_setup prior).2
  refine ⟨fun p h => scale_scope_included e p h.2, ?_,fun p h => scale_scope_included e p h.2⟩
  exact fun p h => c.permissions.write p h.1

theorem scale_image_parent {base : Val} {c : Invocation base} {s : Cpu}
    (prior : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s) :
    Crypto.BlsFp2MulFp.X86_64.ImageBorrow (scaleCall prior).cpu (scope base c.cpu) := by
  refine ⟨fun i j hj => ?_⟩
  have inside := (Crypto.BlsFp2MulFp.X86_64.image_borrowed (scaleCall prior)).code i j hj
  exact scale_scope_included (scale_setup prior).2 _ inside

theorem scale_schedule {base : Val} {c : Invocation base} {s out : Cpu} {events : List Event}
    (prior : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s)
    (path : Crypto.BlsFp2MulFp.X86_64.Path (scaleCall prior).cpu (scaleCall prior).authority (scaleCall prior).cpu events out)
    (env : Environment (scope base c.cpu)) (tick : Nat) (m : Mem)
    (agree : KeepsBorrowed (scope base c.cpu) (scaleCall prior).cpu.mem.read m.read) :
    ∃ finish, Crypto.BlsFp2MulFp.X86_64.ScheduledPath (scaleCall prior).cpu (scaleCall prior).authority env tick
      {(scaleCall prior).cpu with mem := m} events {out with mem := finish} ∧
      KeepsBorrowed (scope base c.cpu) out.mem.read finish.read :=
  path.scheduled env (scale_under_parent prior) (scale_image_parent prior) tick m agree

end Crypto.BlsPsi2.X86_64
