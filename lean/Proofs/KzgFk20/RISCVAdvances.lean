import Proofs.KzgFk20.RISCVCompressScope
import Proofs.KzgG1Lincomb.RISCVSailTransfer
import Proofs.KzgG1Lincomb.RISCVPlatform
import Proofs.KzgG1Fft.RISCVSailTransfer
import Proofs.KzgG1Fft.RISCVPlatform
import Proofs.KzgRootsOfUnity.Qualified.RISCVSailLinked
import Proofs.BlsSkToPk.RISCVChildRun
import Proofs.KzgFk20.Transport
import Proofs.KzgComputeCells.RISCVExtendRun
import Proofs.KzgFk20.RISCVEnter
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

structure Protected (rom : Region → Prop) (w : Session) (entry : CPU) : Prop where
  main : ∀ a : CPU, a.pc = w.base → ∀ z : CPU, SameImage rom entry z →
    Crypto.RISCV64.Linked.Loaded (imagesAt a.pc) z.mem ∧
    (∀ r, ChunkCodePlacement ((imagesAt a.pc).bytes r) ((imagesAt a.pc).address r) z.mem) ∧
    (∀ p, codeBytes a p → (w.area rom).protected p)
  linear : ∀ a : CPU, a.pc = (receiver w.base .linear) → ∀ z : CPU, SameImage rom entry z →
    Crypto.RISCV64.Linked.Loaded (Crypto.Kzg.G1Lincomb.RISCV64.images a) z.mem ∧
    (∀ r, ChunkCodePlacement ((Crypto.Kzg.G1Lincomb.RISCV64.images a).bytes r) ((Crypto.Kzg.G1Lincomb.RISCV64.images a).address r) z.mem) ∧
    (∀ p, Crypto.Kzg.G1Lincomb.RISCV64.codeBytes a p → (w.area rom).protected p)
  fft : ∀ a : CPU, a.pc = (receiver w.base .fft) → ∀ z : CPU, SameImage rom entry z →
    Crypto.RISCV64.Linked.Loaded (Crypto.Kzg.G1Fft.RISCV64.images a) z.mem ∧
    (∀ r, ChunkCodePlacement ((Crypto.Kzg.G1Fft.RISCV64.images a).bytes r) ((Crypto.Kzg.G1Fft.RISCV64.images a).address r) z.mem) ∧
    (∀ p, Crypto.Kzg.G1Fft.RISCV64.codeBytes a p → (w.area rom).protected p)
  roots : ∀ z : CPU, SameImage rom entry z →
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.LinkedCodeLoaded w.rootBase z.mem ∧
    (∀ r : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Routine, ChunkCodePlacement r.bytes (r.address w.rootBase) z.mem) ∧
    (∀ p, Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeBytes w.rootBase p → (w.area rom).protected p)

inductive FinalPath {rom : Region → Prop} {w : Session} (env : Ambient rom w) :
    Nat → Machine → CPU → Events → Machine → CPU → Prop where
  | nil (i j z) : FinalPath env i j z [] j z
  | main {i j z es l y}
      (run : SailRun w.base env.schedule i j z es l y) :
      FinalPath env i j z es l y
  | linear {i j z es l y} (a : CPU) (atBase : a.pc = (receiver w.base .linear))
      (run : Crypto.Kzg.G1Lincomb.RISCV64.SailRun a env.schedule i j z es l y) :
      FinalPath env i j z es l y
  | fft {i j z es l y} (a : CPU) (atBase : a.pc = (receiver w.base .fft))
      (run : Crypto.Kzg.G1Fft.RISCV64.SailRun a env.schedule i j z es l y) :
      FinalPath env i j z es l y
  | roots {i j z es l y}
      (run : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.SailRun env.schedule i j z es l y) :
      FinalPath env i j z es l y
  | compress {i j z es l y} {a : Crypto.BlsG1Compress.RISCV64.Caller w.compressBase}
      (ctx : a.Environment)
      (same : ∀ tick cpu, ctx.schedule.advance tick cpu = env.schedule.advance (i + tick) cpu)
      (run : Crypto.BlsG1Compress.RISCV64.ShiftedExecution ctx j z es y l) :
      FinalPath env i j z es l y
  | append {i j z es l y fs k x} (left : FinalPath env i j z es l y)
      (right : FinalPath env (i + es.length) l y fs k x) : FinalPath env i j z (es ++ fs) k x


structure Finished (env : Ambient rom w) (tick : Nat) (j : Machine) (serial actual t : CPU) (es : Events)
    (last : Machine) (physical out : CPU) : Prop where
  path : FinalPath env tick j actual es last out
  allowed : Allowed rom w es
  seen : t = borrow rom w physical
  same : BorrowAgreement (w.area rom).protected physical out
  frame : ∀ p, ¬(w.area rom).exclusive p → physical.mem.cells p = serial.mem.cells p
  fixed : ∀ r, r = 3#5 ∨ r = 4#5 → physical.reg r = serial.reg r
  state : StateAgrees last out
  system : SystemRegistersAgree j last

def Advances (env : Ambient rom w) (entry s : CPU) (es : Events) (t : CPU) :=
  ∀ (tick : Nat) {serial actual : CPU} {j : Machine}, s = borrow rom w serial →
    BorrowAgreement (w.area rom).protected serial actual → SameImage rom entry serial →
    ScalarBoard j → StateAgrees j actual → ∃ last physical out, Finished env tick j serial actual t es last physical out

theorem actual_image (same : BorrowAgreement (w.area rom).protected serial actual)
    (start : SameImage rom entry serial) : SameImage rom entry actual := by
  intro r h p hp
  exact (same.memory p (.inl (.inr ⟨r,h,hp⟩))).symm.trans (start r h p hp)

theorem Advances.append (d : Boundary rom w b entry) (p : Advances env entry s es t)
    (q : Advances env entry t fs u) : Advances env entry s (es ++ fs) u := by
  intro tick serial actual j seen same start board initial
  obtain ⟨l,full,y,a⟩ := p tick seen same start board initial
  have code : SameImage rom entry full := fun r h p hp =>
    (a.frame p (d.separate p (.inr ⟨r,h,hp⟩))).trans (start r h p hp)
  obtain ⟨last,z,out,x⟩ := q (tick+es.length) a.seen a.same code (board.of_system a.system) a.state
  exact ⟨last,z,out,.append a.path x.path,fun e he => (List.mem_append.mp he).elim (a.allowed e) (x.allowed e),
    x.seen,x.same,fun p h => (x.frame p h).trans (a.frame p h),fun r hr => (x.fixed r hr).trans (a.fixed r hr),
    x.state,a.system.trans x.system⟩

#print axioms Advances.append

end Session

end Crypto.Kzg.Fk20.RISCV64
