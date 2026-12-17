import Proofs.KzgFk20.Transport
import Proofs.KzgComputeCells.RISCVExtendRun
import Proofs.KzgFk20.RISCVAdvances
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {i j k off : Nat}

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
open Crypto.Kzg.ExtendedCells.RISCV64 (coeff poly output table scope fixedRegion constants)

open Crypto.Baseline (CallAccess AccessEvent EnvironmentAccess BorrowScope)
open Crypto.Kzg.ComputeCells.RISCV64 (nested nested_holds history_keeps history_permissions history_readable)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.SailPort

open Crypto.BlsFp6Mul.RISCV64 (restrictPerm restricted_read restricted_write)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.RISCV64.SailPort

open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.BlsSkToPk.RISCV64 (shifted restrictSchedule)
variable {entry serial actual physical out : CPU} {env : Ambient rom w} {tick : Nat}
variable {board₀ last : Machine}

theorem main_advances (code : Protected rom w entry)
    (path : Crypto.RISCV64.Linked.Replay (imagesAt w.base) s es t) : Advances env entry s es t := by
  intro tick serial actual j seen same start board initial
  let a : CPU := { entry with pc := w.base }
  have pc : a.pc = w.base := rfl
  have rights := path.borrowed_accesses (scope := w.area rom) (by
    rw [seen]; exact restricted_scope _ _)
  obtain ⟨full,q,clip,frame⟩ := restore_replay (scope := w.area rom) path serial seen
  obtain ⟨loaded,place,held⟩ := code.main a pc actual (actual_image same start)
  have original := (code.main a pc serial start).1
  obtain ⟨out,scheduled,agree⟩ := q.scheduled env.schedule tick same
    (fun i hi r hr => within_scope (rights i hi r hr)) (fun i k hk => held _ ⟨i,k,Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 2),rfl⟩)
  obtain ⟨last,sail,state,sys⟩ := scheduled_transfer_preserves_system a scheduled loaded place held
    env.ram rights board initial
  refine ⟨last,full,out,.main sail,rights,clip,agree,frame,?_,state,sys⟩
  exact replay_platform a serial full q original

theorem linear_advances (code : Protected rom w entry) (a : CPU) (pc : a.pc = (receiver w.base .linear))
    (path : Crypto.RISCV64.Linked.Replay (Crypto.Kzg.G1Lincomb.RISCV64.images a) s es t) : Advances env entry s es t := by
  intro tick serial actual j seen same start board initial

  have rights := path.borrowed_accesses (scope := w.area rom) (by
    rw [seen]; exact restricted_scope _ _)
  obtain ⟨full,q,clip,frame⟩ := restore_replay (scope := w.area rom) path serial seen
  obtain ⟨loaded,place,held⟩ := code.linear a pc actual (actual_image same start)
  have original := (code.linear a pc serial start).1
  obtain ⟨out,scheduled,agree⟩ := q.scheduled env.schedule tick same
    (fun i hi r hr => within_scope (rights i hi r hr)) (fun i k hk => held _ ⟨i,k,Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 2),rfl⟩)
  obtain ⟨last,sail,state,sys⟩ := Crypto.Kzg.G1Lincomb.RISCV64.scheduled_transfer_preserves_system a scheduled loaded place held
    env.ram rights board initial
  refine ⟨last,full,out,.linear a pc sail,rights,clip,agree,frame,?_,state,sys⟩
  exact Crypto.Kzg.G1Lincomb.RISCV64.replay_platform a serial full q original

theorem fft_advances (code : Protected rom w entry) (a : CPU) (pc : a.pc = (receiver w.base .fft))
    (path : Crypto.RISCV64.Linked.Replay (Crypto.Kzg.G1Fft.RISCV64.images a) s es t) : Advances env entry s es t := by
  intro tick serial actual j seen same start board initial

  have rights := path.borrowed_accesses (scope := w.area rom) (by
    rw [seen]; exact restricted_scope _ _)
  obtain ⟨full,q,clip,frame⟩ := restore_replay (scope := w.area rom) path serial seen
  obtain ⟨loaded,place,held⟩ := code.fft a pc actual (actual_image same start)
  have original := (code.fft a pc serial start).1
  obtain ⟨out,scheduled,agree⟩ := q.scheduled env.schedule tick same
    (fun i hi r hr => within_scope (rights i hi r hr)) (fun i k hk => held _ ⟨i,k,Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 2),rfl⟩)
  obtain ⟨last,sail,state,sys⟩ := Crypto.Kzg.G1Fft.RISCV64.scheduled_transfer_preserves_system a scheduled loaded place held
    env.ram rights board initial
  refine ⟨last,full,out,.fft a pc sail,rights,clip,agree,frame,?_,state,sys⟩
  exact Crypto.Kzg.G1Fft.RISCV64.replay_platform a serial full q original

theorem roots_advances (code : Protected rom w entry)
    (path : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.LinkedReplay w.rootBase s es t) : Advances env entry s es t := by
  intro tick serial actual j seen same start board initial

  have rights := path.borrowed_accesses (scope := w.area rom) (by
    rw [seen]; exact restricted_scope _ _)
  obtain ⟨full,q,clip,frame⟩ := path.restore (w.area rom) serial seen
  obtain ⟨loaded,place,held⟩ := code.roots actual (actual_image same start)
  have original := (code.roots serial start).1
  obtain ⟨out,scheduled,agree⟩ := q.scheduled env.schedule tick same
    (fun i hi r hr => within_scope (rights i hi r hr)) (fun i k hk => held _ ⟨i,k,Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 2),rfl⟩)
  obtain ⟨last,sail,state,sys⟩ := Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.scheduled_transfer_preserves_system scheduled loaded place held
    env.ram rights board initial
  refine ⟨last,full,out,.roots sail,rights,clip,agree,frame,?_,state,sys⟩
  have g := q.keeps_global_registers original
  rintro r (rfl|rfl)
  · exact g.1
  · exact g.2

theorem reverse_advances (code : Protected rom w entry)
    (path : w.ReversePath b s es t) : Advances env entry s es t := by
  let a : CPU := { entry with pc := receiver w.base .fft }
  apply fft_advances code a rfl
  apply Crypto.Kzg.G1Fft.RISCV64.embed_scalar (r := .reversal) (ops := Crypto.KzgBitReversal.RISCV64.callCode 7 144) rfl
  have target : Crypto.Kzg.G1Fft.RISCV64.reversalBase a.pc = w.reverseBase := by
    change w.base + BitVec.ofInt 64 (-224) + BitVec.ofInt 64 16000 = w.base + BitVec.ofInt 64 15776
    rw [BitVec.add_assoc]; rfl
  change Crypto.Poly1305.RISCV64.Replay _ (Crypto.Kzg.G1Fft.RISCV64.reversalBase a.pc) _ _ _ _
  rw [target]
  exact path

#print axioms reverse_advances

end Session

end Crypto.Kzg.Fk20.RISCV64
