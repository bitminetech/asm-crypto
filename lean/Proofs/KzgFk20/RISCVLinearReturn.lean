import Proofs.KzgFk20.RISCVLinearPass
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

open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)

open Crypto.RISCV64.Linked (Loaded Images Replay)

theorem retains {I J : Type} {f : Images I} {g : Images J} (path : Replay f s es t)
    (image : Loaded g s.mem) : Loaded g t.mem := by
  induction path with
  | nil => exact image
  | step _ allowed _ ih => exact ih (image.after_step allowed)

theorem Ready.transport {I : Type} {f : Images I} (a : w.Ready b s)
    (path : Replay f s es t) : w.Ready b t := by
  have pm := path.keeps_permissions
  refine ⟨retains path a.code,⟨a.exec.align,(exec_of_perm pm _ _).trans a.exec.executable⟩,?_,
    fun p hp => (write_of_perm pm _ _).trans (a.write p hp)⟩
  intro p hp
  simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
    path.keeps_access (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using a.read p hp)

theorem LinearPass.ready (p : w.LinearPass b u t fs e) (a : w.Ready b u) : w.Ready b t :=
  a.transport p.path

structure StableAt (w : Session) (m : Arm64.Memory) (s : CPU) : Prop where
  frame : Unchanged w.req w.frame m (view s)
  perm : ∀ p, s.mem.perm p = m.perm p

theorem StableAt.parent (a : w.StableAt m s) (path : w.Parent b s es t)
    (keep : Preserved w.req w.frame (view s) (view t)) : w.StableAt m t :=
  ⟨fun p h k => (keep.frame p h k).trans (a.frame p h k),fun p => (path.keeps_permissions p).trans (a.perm p)⟩

theorem StableAt.linear (a : w.StableAt m u) (p : w.LinearPass b u t fs e)
    (keep : Preserved w.req w.frame (view u) (view t)) : w.StableAt m t :=
  ⟨fun q h k => (keep.frame q h k).trans (a.frame q h k),fun q => (p.path.keeps_permissions q).trans (a.perm q)⟩

structure LinearSetup (rom : Region → Prop) (w : Session) (b : Bool) (m : Arm64.Memory) : Prop where
  room : 1616 ≤ w.frame.child
  back : link w.base .linear &&& ~~~(1#64) = link w.base .linear
  image : ∀ e < 63, ∀ u : CPU, u.pc = receiver w.base .linear → u.reg 2#5 = w.frame.low →
    G1Lincomb.RISCV64.request u (width e) (G1Lincomb.required (width e)) = w.req.combination e →
    w.StableAt m u → LinearImage rom w b u e

structure LinearAt (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory) (s : CPU) (e : Nat) : Prop where
  here : w.At b s (if e < 63 then 64 else 154) (e+1)
  stable : w.StableAt m s
  data : Building w.req st m (view s) e

theorem LinearAt.start (a : w.LinearAt b st m s e) (he : e < 63) :
    w.At b s 64 (e+1) := by simpa [he] using a.here

structure Selected (rom : Region → Prop) (w : Session) (b : Bool) (st : TrustedSetup)
    (m : Arm64.Memory) (s u : CPU) (es : Events) (e : Nat) : Prop where
  launch : w.IntoLinear b s u es e
  stable : w.StableAt m u
  keep : Preserved w.req w.frame (view s) (view u)
  data : Building w.req st m (view u) e
  child : G1Lincomb.RISCV64.Admission rom (linearCtx w b u e)

theorem LinearAt.select (a : w.LinearAt b st m s e) (he : e < 63)
    (setup : LinearSetup rom w b m) (input : w.req.Inputs st m) :
    Selected rom w b st m s (w.linearEntry s) (w.linearEvents s) e := by
  have go := (a.start he).enter_linear he
  obtain ⟨entry,data,keep⟩ := a.data.headers w.layout he input go.store
  have fixed := a.stable.parent go.path keep
  have image := setup.image e he _ go.pc go.stack go.request fixed
  exact ⟨go,fixed,keep,data,go.admit_linear he setup.room image setup.back entry⟩

#print axioms LinearAt.select
#print axioms LinearPass.ready

end Session

end Crypto.Kzg.Fk20.RISCV64
