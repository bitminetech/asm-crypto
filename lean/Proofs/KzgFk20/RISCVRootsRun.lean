import Proofs.KzgFk20.RISCVFftRun
import Proofs.KzgFk20.RISCVRootsPass
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : CPU}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (stackArea tableArea)

structure RanRoots (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory)
    (s t : CPU) (es : Events) : Prop where
  path : ∃ u front tail, es = front ++ tail ∧ w.IntoRoots b s u front 128 ∧ w.RootsPass b u t tail
  keep : Preserved w.req w.frame (view s) (view t)
  done : w.AtFft b st m t

theorem ToRoots.finish (a : w.ToRoots b st m s u es) (p : w.RootsPass b u t fs) :
    w.RanRoots b st m s t (es ++ fs) := by
  have keep := p.frame.keep w.layout (fun q hq => .inl (w.layout.valid.roots_inside q hq))
  have table := a.data.table w.layout.valid (p.frame.keeps w.layout)
  have ready := a.launch.ready.after_call ⟨p.path.keeps_permission,p.path.keeps_readable⟩ keep
  have stable : w.StableAt m t :=
    ⟨fun q h k => (keep.frame q h k).trans (a.stable.frame q h k),fun q => (p.path.keeps_permission q).trans (a.stable.perm q)⟩
  exact ⟨⟨u,es,fs,rfl,a.launch,p⟩,a.keep.trans keep,a.launch.back p.ret ready,stable,table,p.result⟩

theorem Padded.run_pair (a : w.Padded b st m s) (g : w.Padded b' st' n t)
    (left : w.RootsSetup b m) (right : w.RootsSetup b' n) :
    ∃ x y es, w.RanRoots b st m s x es ∧ w.RanRoots b' st' n t y es ∧ es.length ≤ 7 + rootsBound := by
  have l := a.enter left
  have r := g.enter right
  obtain ⟨events,count⟩ := a.here.enter_roots_pair g.here
  rw [←events] at r
  obtain ⟨x,y,fs,p,q,bound⟩ := roots_pair l r
  refine ⟨x,y,_,l.finish p,r.finish q,?_⟩
  rw [List.length_append,count]
  exact Nat.add_le_add (by decide) bound

#print axioms Padded.run_pair

end Session

end Crypto.Kzg.Fk20.RISCV64
