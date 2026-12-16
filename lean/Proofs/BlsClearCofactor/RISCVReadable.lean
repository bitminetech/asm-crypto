import Proofs.BlsClearCofactor.RISCVPhysical
import Proofs.BlsFpPow.RISCVStandardCaptureWorking

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsClearCofactorImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}

variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

def Readable (s t : CPU) := ∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true

theorem Readable.trans (xy : Readable t u) (yz : Readable s t) : Readable s u :=
  fun p n a => xy p n (yz p n a)

theorem poly_read {bytes ops} (path : Poly1305.RISCV64.Replay bytes base s ops e t) :
    Readable s t := by
  induction path with
  | nil => exact fun _ _ h => h
  | @step start _ op _ _ _ _ _ ih => exact fun p n h => ih p n ((op.memory_grants start p n).2 h)

theorem power_read (path : BlsFpPow.RISCV64.Standard.Native base s e t) : Readable s t := by
  induction path with
  | done => exact fun _ _ h => h
  | wrapper run _ ih => exact ih.trans run.keeps_read
  | product _ _ run _ ih => exact ih.trans (poly_read run)

theorem arith_read (path : Replay (linkedAt entry) s e t) : Readable s t := by
  induction path with
  | nil => exact fun _ _ h => h
  | @step start _ _ op _ _ _ _ ih =>
    intro p n h
    apply ih
    cases op with
    | core child => exact child.keeps_read start p n h
    | shiftRight => exact h

theorem segment_read {bytes} (path : P256.ModAdd.RISCV64.Linked.Replay bytes base s e t) : Readable s t := by
  induction path with
  | nil => exact fun _ _ h => h
  | @step start _ op _ _ _ _ ih => exact fun p n h => ih p n (op.keeps_read start p n h)

open Crypto.BlsFpInverse.RISCV64.Standard (linkStep)

private theorem changed_mem (s : CPU) (i : Reg) (v pc : Addr) :
    ({s.put i v with pc := pc} : CPU).mem = s.mem := rfl

private theorem link_mem (s : CPU) : (linkStep s).mem = s.mem :=
  changed_mem s 1#5 (s.pc + 4#64)
    ((s.reg 1#5 + BlsFpInverse.RISCV64.Standard.linkImmediate.signExtend 64) &&& ~~~1#64)

private theorem link_read (s : CPU) : Readable s (linkStep s) := by
  intro p n h
  rw [link_mem]
  exact h

private theorem join_read {x y : List (Array UInt8)} {i j : List Crypto.Poly1305.RISCV64.Op}
    {addr : Addr} (paths : ∃ front mid back entered after,
      e = front ++ (f ++ (mid ++ back)) ∧
      Crypto.Poly1305.RISCV64.Replay x s.pc s i front entered ∧
      BlsFpPow.RISCV64.Standard.Native addr (linkStep entered) mid after ∧
      Crypto.Poly1305.RISCV64.Replay y after.pc after j back t)
    : Readable s t := by
  obtain ⟨_,_,_,_,_,_,first,middle,last⟩ := paths
  exact (poly_read last).trans (((power_read middle).trans (link_read _)).trans (poly_read first))

theorem inverse_read (path : BlsFpInverse.RISCV64.Standard.EnclosingFull (base := base) s e t)
    : Readable s t := by
  exact join_read path.replay

theorem fp2_read (path : BlsFp2Inverse.RISCV64.FullPath base s e t) : Readable s t := by
  induction path with
  | empty => exact fun _ _ h => h
  | segment run => exact segment_read run
  | inverse run => exact inverse_read run
  | append _ _ x y => exact y.trans x

theorem affine_read (path : BlsG2Affine.RISCV64.Ambient.FullPath entry s e t) : Readable s t := by
  induction path with
  | nil => exact fun _ _ h => h
  | segment run => exact segment_read run
  | inverse run => exact fp2_read run
  | append _ _ x y => exact y.trans x

theorem psi_read (path : BlsPsi.RISCV64.FullPath base entry s e t) : Readable s t := by
  induction path with
  | nil => exact fun _ _ h => h
  | segment _ run => exact segment_read run
  | affine _ run => exact affine_read run
  | append _ _ x y => exact y.trans x

theorem psi2_read (path : BlsPsi2.RISCV64.FullPath base entry s e t) : Readable s t := by
  induction path with
  | nil => exact fun _ _ h => h
  | segment _ run => exact segment_read run
  | affine _ run => exact affine_read run
  | append _ _ x y => exact y.trans x

theorem Physical.readable (path : Physical entry ctx tick m s a e m' t b) : Readable s t := by
  induction path with
  | arithmetic run _ _ => exact arith_read run
  | psi _ run _ => exact psi_read run
  | psi2 _ run _ => exact psi2_read run
  | append _ _ x y => exact y.trans x

#print axioms Physical.readable
end Crypto.BlsClearCofactor.RISCV64
