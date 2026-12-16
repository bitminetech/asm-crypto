import Proofs.BlsClearCofactor.RISCVPhysical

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

theorem segment_perm {bytes} (path : P256.ModAdd.RISCV64.Linked.Replay bytes base s e t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | @step start _ op _ _ _ _ ih => exact ih.trans (op.permissions start p)

open Crypto.BlsFpInverse.RISCV64.Standard (linkStep)

private theorem changed_mem (s : CPU) (i : Reg) (v pc : Addr) :
    ({s.put i v with pc := pc} : CPU).mem = s.mem := rfl

private theorem link_mem (s : CPU) : (linkStep s).mem = s.mem :=
  changed_mem s 1#5 (s.pc + 4#64)
    ((s.reg 1#5 + BlsFpInverse.RISCV64.Standard.linkImmediate.signExtend 64) &&& ~~~1#64)

private theorem link_perm (s : CPU) (p : Addr) : (linkStep s).mem.perm p = s.mem.perm p :=
  congrArg (fun mem : Crypto.RISCV64.Memory => mem.perm p) (link_mem s)

private theorem join_perm {x y : List (Array UInt8)} {i j : List Crypto.Poly1305.RISCV64.Op}
    {addr : Addr} (paths : ∃ front mid back entered after,
      e = front ++ (f ++ (mid ++ back)) ∧
      Crypto.Poly1305.RISCV64.Replay x s.pc s i front entered ∧
      BlsFpPow.RISCV64.Standard.Native addr (linkStep entered) mid after ∧
      Crypto.Poly1305.RISCV64.Replay y after.pc after j back t)
    (p : Addr) : t.mem.perm p = s.mem.perm p := by
  obtain ⟨_,_,_,_,_,_,first,middle,last⟩ := paths
  exact (BlsFpPow.RISCV64.Standard.Replay.keeps_perm last p).trans
    (((middle.perm p).trans (link_perm _ p)).trans (BlsFpPow.RISCV64.Standard.Replay.keeps_perm first p))

theorem inverse_perm (path : BlsFpInverse.RISCV64.Standard.EnclosingFull (base := base) s e t)
    (p : Addr) : t.mem.perm p = s.mem.perm p := by
  exact join_perm path.replay p

theorem fp2_perm (path : BlsFp2Inverse.RISCV64.FullPath base s e t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | empty => rfl
  | segment run => exact segment_perm run p
  | inverse run => exact inverse_perm run p
  | append _ _ x y => exact y.trans x

theorem affine_perm (path : BlsG2Affine.RISCV64.Ambient.FullPath entry s e t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | segment run => exact segment_perm run p
  | inverse run => exact fp2_perm run p
  | append _ _ x y => exact y.trans x

theorem psi_perm (path : BlsPsi.RISCV64.FullPath base entry s e t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | segment _ run => exact segment_perm run p
  | affine _ run => exact affine_perm run p
  | append _ _ x y => exact y.trans x

theorem psi2_perm (path : BlsPsi2.RISCV64.FullPath base entry s e t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | segment _ run => exact segment_perm run p
  | affine _ run => exact affine_perm run p
  | append _ _ x y => exact y.trans x

theorem Physical.perm (path : Physical entry ctx tick m s a e m' t b) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | arithmetic run _ _ => exact run.keeps_permissions p
  | psi _ run _ => exact psi_perm run p
  | psi2 _ run _ => exact psi2_perm run p
  | append _ _ x y => exact y.trans x

#print axioms Physical.perm
end Crypto.BlsClearCofactor.RISCV64
