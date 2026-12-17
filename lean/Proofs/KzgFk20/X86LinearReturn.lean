import Proofs.KzgFk20.X86LinearPass
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : Cpu}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)

theorem Ready.transport (a : w.Ready b s)
    (stable : ∀ p, ¬(w.auth b).writable p → t.mem.read p = s.mem.read p) :
    w.Ready b t := by
  refine ⟨?_,a.rights,a.read,a.write⟩
  intro i hi
  exact (congrArg UInt8.ofBitVec (stable _ (a.rights.separate _ (a.rights.code i hi).2))).trans (a.code i hi)

theorem LinearPass.ready (p : w.LinearPass b u t fs e) (a : w.Ready b u) : w.Ready b t :=
  a.transport (fun ptr no => p.path.keeps_unwritable ptr (fun h => no h.1))

structure StableAt (w : Session) (m : Arm64.Memory) (s : Cpu) : Prop where
  frame : Unchanged w.req w.frame m (view s)

theorem StableAt.parent (a : w.StableAt m s) (path : w.Parent b s es t)
    (keep : Preserved w.req w.frame (view s) (view t)) : w.StableAt m t :=
  ⟨fun p h k => (keep.frame p h k).trans (a.frame p h k)⟩

theorem StableAt.linear (a : w.StableAt m u) (p : w.LinearPass b u t fs e)
    (keep : Preserved w.req w.frame (view u) (view t)) : w.StableAt m t :=
  ⟨fun q h k => (keep.frame q h k).trans (a.frame q h k)⟩

structure LinearSetup (rom : Region → Prop) (w : Session) (b : Bool) (m : Arm64.Memory) : Prop where
  room : 1488 ≤ w.frame.child
  target : Targets w
  back : canonical (link w.base .linear) = true
  image : ∀ e < 63, ∀ u : Cpu, u.rip = receiver w.adx w.base .linear → u.regs.get .rsp = w.frame.low - 8#64 →
    G1Lincomb.X86_64.request u (width e) (G1Lincomb.required (width e)) = w.req.combination e →
    w.StableAt m u → LinearImage rom w b u e

structure LinearAt (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory) (s : Cpu) (e : Nat) : Prop where
  here : w.At b s (if e < 63 then 57 else 170) (e+1)
  stable : w.StableAt m s
  data : Building w.req st m (view s) e

theorem LinearAt.start (a : w.LinearAt b st m s e) (he : e < 63) :
    w.At b s 57 (e+1) := by simpa [he] using a.here

structure Selected (rom : Region → Prop) (w : Session) (b : Bool) (st : TrustedSetup)
    (m : Arm64.Memory) (s u : Cpu) (es : Events) (e : Nat) : Prop where
  launch : w.IntoLinear b s u es e
  stable : w.StableAt m u
  keep : Preserved w.req w.frame (view s) (view u)
  data : Building w.req st m (view u) e
  child : G1Lincomb.X86_64.Admission rom (linearCtx w b u e)

theorem LinearAt.select (a : w.LinearAt b st m s e) (he : e < 63)
    (setup : LinearSetup rom w b m) (input : w.req.Inputs st m) :
    Selected rom w b st m s (w.linearEntry s) (w.linearEvents s) e := by
  have go := (a.start he).enter_linear he setup.target
  obtain ⟨entry,data,keep⟩ := a.data.headers w.layout he input go.store
  have fixed := a.stable.parent go.path keep
  have image := setup.image e he _ go.pc go.stack go.request fixed
  exact ⟨go,fixed,keep,data,go.admit_linear he setup.room image setup.back entry⟩

#print axioms LinearAt.select
#print axioms LinearPass.ready

end Session

end Crypto.Kzg.Fk20.X86_64
