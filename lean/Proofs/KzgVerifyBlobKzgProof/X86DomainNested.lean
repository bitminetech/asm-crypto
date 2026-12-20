import Proofs.KzgVerifyBlobKzgProof.X86DomainIdle

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Domain.Qualified.X86_64

open Crypto.Baseline X86
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.KzgBitReversal.X86_64 (callScope)
variable {p : Profile} {base : Val} {s t : Cpu} {sc : BorrowScope}
    {env : Crypto.X86_64.Environment sc} {es : List Event} {tick : Nat}

open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.X86_64 (ReportedAccess)
open Crypto.ARM64.Imported (caller_region_contains_offset)

inductive Nested (p : Profile) (base : Val) (env : Crypto.X86_64.Environment sc) :
    Nat → Cpu → List Event → Cpu → Prop where
  | phases {a b d : Authority} {s m n r y z : Cpu} {u v w x f : List Event} {tick : Nat}
      (first : LinkedSchedule (family p base) a env tick s u m)
      (roots : RootsOfUnity.Qualified.X86_64.LinkedSchedule (rootsBase base) b env (tick+u.length) m v n)
      (second : LinkedSchedule (family p base) a env (tick+u.length+v.length) n w r)
      (reverse : Crypto.KzgBitReversal.X86_64.ScheduledExecution Crypto.KzgBitReversal.x86Instructions
        (reversalBase p base) d env (tick+u.length+v.length+w.length) r x y)
      (last : LinkedSchedule (family p base) a env (tick+u.length+v.length+w.length+x.length) y f z) :
      Nested p base env tick s (u ++ v ++ w ++ x ++ f) z

variable {c : Call p base}

theorem reverse_code (h : Parent c sc) {entry : Cpu} (ready : ReversalReady p base c.cpu entry) :
    ∀ j < byteLength Crypto.KzgBitReversal.x86Instructions,
      sc.protected (reversalBase p base + BitVec.ofNat 64 j) := by
  intro i hi
  rw [Crypto.KzgBitReversal.X86_64.image_length] at hi
  apply h.held
  apply c.ready.reversal_protected ready
  exact .inl (.inl (caller_region_contains_offset _ (c.ready.native_reversal ready).codeExtent i hi))

theorem nested {silent : Environment c.ready}
    (idle : Stationary silent) (h : Parent c sc) (path : Scheduled c silent es t)
    (env : Crypto.X86_64.Environment sc) (tick : Nat) (initial : Mem)
    (same : KeepsBorrowed sc c.cpu.mem.read initial.read) :
    ∃ out, Nested p base env tick {c.cpu with mem := initial} es {t with mem := out} ∧
      KeepsBorrowed sc t.mem.read out.read := by
  cases path with
  | @phases u v w x f m mid entry done out first roots second bit last =>
    have a := wrapper_idle idle first.ran
    have b := roots_idle idle roots.ran
    have d := wrapper_idle idle second.ran
    have z := wrapper_idle idle last.ran
    obtain ⟨_,rev⟩ := reversal_idle (env := shifted silent (u.length + v.length + w.length)
      (c.ready.reversal_protected second.ready) (c.ready.reversal_use second.ready))
      (fun i s => idle (u.length + v.length + w.length + i) s) bit.ran
    have rights := h.grants c.ready.permissions
    have image := fun r i j => h.held _ (c.ready.wrapper_held r i j)
    obtain ⟨m1,r1,k1⟩ := a.scheduled env rights image tick initial same
    obtain ⟨m2,r2,k2⟩ := b.scheduled env (h.grants c.ready.root_scoped)
      (fun r i j => h.held _ (c.ready.root_protected _ (.inl (c.ready.native_roots.wrapper_shared r i j))))
      (fun i j => h.held _ (c.ready.root_protected _ (.inl (c.ready.native_roots.multiply_shared i j))))
      (tick+u.length) m1 k1
    obtain ⟨m3,r3,k3⟩ := d.scheduled env rights image (tick+u.length+v.length) m2 k2
    have access (e : Event) (he : e ∈ x) : CallAccess sc (ReportedAccess e.1 e.2.1 e.2.2) := by
      have granted := bit.accesses e he
      exact h.access ⟨fun q hq => c.ready.reversal_protected second.ready q (granted.1 q hq),
        fun q hq => c.ready.reversal_use second.ready q (granted.2.1 q hq),granted.2.2⟩
    obtain ⟨m4,r4,k4⟩ := rev.scheduled env access (reverse_code h second.ready)
      (tick+u.length+v.length+w.length) m3 k3
    obtain ⟨m5,r5,k5⟩ := z.scheduled env rights image (tick+u.length+v.length+w.length+x.length) m4 k4
    exact ⟨m5,.phases r1 r2 r3 r4 r5,k5⟩

#print axioms reverse_code
#print axioms nested

end Crypto.Kzg.Domain.Qualified.X86_64
