import Proofs.KzgFk20.RISCVRestoreCompression
import Proofs.KzgFk20.RISCVCompressEntry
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

open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.BlsFpInverse.RISCV64.Standard (linkStep)

structure Retains (s t : CPU) : Prop where
  perm : ∀ p, t.mem.perm p = s.mem.perm p
  read : ∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true

theorem Retains.trans (p : Retains s t) (q : Retains t u) : Retains s u :=
  ⟨fun i => (q.perm i).trans (p.perm i),fun i n h => q.read i n (p.read i n h)⟩

theorem Retains.refl (s : CPU) : Retains s s := ⟨fun _ => rfl,fun _ _ h => h⟩

theorem Retains.segment {bytes base} (p : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s es t) :
    Retains s t := by
  induction p with
  | nil => exact .refl _
  | @step start _ op _ _ _ _ ih => exact Retains.trans (t := op.step start) ⟨op.permissions start,op.keeps_read start⟩ ih

theorem Retains.poly {bytes base ops} (p : Crypto.Poly1305.RISCV64.Replay bytes base s ops es t) :
    Retains s t := by
  induction p with
  | nil => exact .refl _
  | @step start _ op _ _ _ _ _ ih => exact Retains.trans (t := op.step start) ⟨op.permissions start,fun i j => (op.memory_grants start i j).2⟩ ih

theorem Retains.power {base} (p : Crypto.BlsFpPow.RISCV64.Standard.Native base s es t) :
    Retains s t := by
  induction p with
  | done => exact .refl _
  | wrapper run _ ih => exact Retains.trans ⟨run.keeps_permission,run.keeps_read⟩ ih
  | product _ _ run _ ih => exact (Retains.poly run).trans ih

private theorem changed_mem (s : CPU) (i : Crypto.RISCV64.Reg) (v pc : Addr) :
    ({s.put i v with pc := pc} : CPU).mem = s.mem := rfl

private theorem link_mem (s : CPU) : (linkStep s).mem = s.mem :=
  changed_mem s 1#5 (s.pc + 4#64)
    ((s.reg 1#5 + Crypto.BlsFpInverse.RISCV64.Standard.linkImmediate.signExtend 64) &&& ~~~1#64)

theorem Retains.link (s : CPU) : Retains s (linkStep s) := by
  constructor
  · intro p;rw [link_mem]
  · intro p n h;rw [link_mem];exact h

theorem Retains.affine (p : Crypto.BlsG1Affine.RISCV64.Ambient.FullPath u s es t) :
    Retains s t := by
  induction p with
  | nil => exact .refl _
  | segment run => exact .segment run
  | multiply _ run => exact .poly run
  | inverse _ a d g => exact (((Retains.poly a).trans (.link _)).trans (.power d)).trans (.poly g)
  | append _ _ x y => exact x.trans y

theorem Retains.compress {base} (p : Crypto.BlsG1Compress.RISCV64.FullPath base u s es t) :
    Retains s t := by
  induction p with
  | wrapper run => exact .segment run
  | field _ run => exact .poly run
  | affine _ run => exact .affine run
  | append _ _ x y => exact x.trans y

theorem Ready.after_call (a : w.Ready b s) (h : Retains s t) (keep : Preserved w.req w.frame (view s) (view t)) :
    w.Ready b t := by
  refine ⟨⟨?_,?_⟩,⟨a.exec.align,(exec_of_perm h.perm _ _).trans a.exec.executable⟩,
    fun p hp => h.read p 1 (a.read p hp),fun p hp => (write_of_perm h.perm _ _).trans (a.write p hp)⟩
  · intro i j hj
    let p := (imagesAt w.base).address i + BitVec.ofNat 64 j
    have no (x : w.req.writable p ∨ w.frame.area.Contains p) : False := by
      have hit := (allPerm_true_iff s.mem (fun a => a.w && !a.x) p 1).mp (a.write p x) 0 (by decide)
      have ro : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := a.code.readOnly i j hj
      have yes : ((s.mem.perm p).w && !(s.mem.perm p).x) = true := by simpa using hit
      exact Bool.noConfusion (ro.symm.trans yes)
    have same := keep.frame p (fun x => no (.inr x)) (fun x => no (.inl x))
    exact (congrArg UInt8.ofBitVec (read8_of_cell p same)).trans (a.code.bytes i j hj)
  · intro i j hj
    simpa only [h.perm] using a.code.readOnly i j hj

#print axioms Retains.compress
#print axioms Ready.after_call

end Session

end Crypto.Kzg.Fk20.RISCV64
