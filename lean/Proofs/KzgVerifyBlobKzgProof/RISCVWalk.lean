import Proofs.KzgBlobToPoly.RISCVSchedule
import Proofs.KzgVerifyImpl.RISCVSchedule
import Proofs.KzgVerifyBlobKzgProof.RISCVEvalRun
import Proofs.KzgVerifyBlobKzgProof.RISCVHashRun
import Proofs.KzgVerifyBlobKzgProof.RISCVParseRun
import Proofs.KzgVerifyBlobKzgProof.RISCVCode

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)

open Crypto.Baseline (BorrowScope)
variable {sc : BorrowScope}

variable {arg : VerifyImpl.Input}

open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage PolyImage poly_stable)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsClearCofactor.RISCV64 (Trace)
open Crypto.RISCV64 (BorrowAgreement)
variable {e : Trace} {x : CPU}

theorem wrapper_walk (run : Replay base s e t) (image : TextImage riscvInstructions base s) :
    Walk s e t := by
  refine .scalar (base := base) image wrapper_sail ?_
  clear image
  induction run with
  | nil => exact .nil _
  | @step a b op tail fetch grant _ ih => exact .step (op := op) fetch grant ih

private def packedChunk (c : Array UInt8) : Bool :=
  c.size == if ((c[1]!.toBitVec).append (c[0]!.toBitVec)).setWidth 2 = 3#2 then 4 else 2

theorem scalar_image (i : Crypto.Kzg.FrFromBytes.RISCV64.Image) : PolyImage i.bytes := by
  cases i with
  | parser =>
    have h : (Crypto.Kzg.FrFromBytes.RISCV64.Image.parser.bytes).all packedChunk = true := by decide +kernel
    exact ⟨⟨Crypto.Kzg.FrFromBytes.RISCV64.wrapper_valid,Crypto.Kzg.FrFromBytes.RISCV64.sail_certificate⟩,fun c hc => beq_iff_eq.mp (List.all_eq_true.mp h c hc)⟩
  | multiply =>
    have h : Crypto.Kzg.FrMul.riscvInstructions.all packedChunk = true := by decide +kernel
    exact ⟨⟨Crypto.Kzg.FrMul.RISCV64.operand_forms,Crypto.Kzg.FrMul.RISCV64.sail_certificate⟩,
      fun c hc => beq_iff_eq.mp (List.all_eq_true.mp h c hc)⟩

theorem parse_image (i : Crypto.Kzg.BlobToPoly.RISCV64.Image) : PolyImage i.bytes := by
  cases i with
  | wrapper =>
    have h : Crypto.Kzg.BlobToPoly.riscvInstructions.all packedChunk = true := by decide +kernel
    exact ⟨⟨Crypto.Kzg.BlobToPoly.RISCV64.wrapper_valid,Crypto.Kzg.BlobToPoly.RISCV64.sail_certificate⟩,
      fun c hc => beq_iff_eq.mp (List.all_eq_true.mp h c hc)⟩
  | child i => exact scalar_image i

theorem parse_walk (run : Crypto.Kzg.BlobToPoly.RISCV64.Path base s e t)
    (image : ∀ i : Crypto.Kzg.BlobToPoly.RISCV64.Image, TextImage i.bytes (i.address base) s) : Walk s e t := by
  induction run with
  | nil => exact .nil _
  | cons i block _ ih =>
    exact .append (.poly (image i) (parse_image i) block)
      (ih (fun j => (image j).advance (poly_stable block)))

theorem Parsing.walk (h : Parsing base s e t) : Walk s e t := by
  cases h with
  | pass c r => exact parse_walk r.path (fun i => ⟨c.images i,c.executable i⟩)

variable {img : Crypto.Kzg.Challenge.RISCV64.Image}
structure Program (img : Crypto.Kzg.Challenge.RISCV64.Image) (l : Layout) (v : Input) (base : Addr) (sc : BorrowScope) (a : CPU) : Prop where
  setup : Plan img l v base sc a
  grants : Crypto.Kzg.VerifyImpl.RISCV64.Stages.Grants sc (base + BitVec.ofInt 64 (delta .verify)) a
  images : Crypto.Kzg.VerifyImpl.RISCV64.Stages.Images (base + BitVec.ofInt 64 (delta .verify)) sc
  executable : a.mem.canExec base (byteLength riscvInstructions + 2) = true
  evalScope : ∀ {s}, CalcLaunch l v base a s .evaluate →
    Crypto.BlsClearCofactor.RISCV64.Included (Crypto.Kzg.Evaluate.RISCV64.sc s) sc
  placement : ∀ {s x c}, Launched l v base a s c → c.point → BorrowAgreement sc.protected s x →
    Placement (base + BitVec.ofInt 64 (delta c)) sc x

theorem Program.granted (p : Program img l v base sc a)
    (h : Effect l v (stack a) (memory a) (memory s)) : Crypto.Kzg.VerifyImpl.RISCV64.Stages.Grants sc (base + BitVec.ofInt 64 (delta .verify)) s :=
  p.grants.keep h.access.perms

theorem Program.text (p : Program img l v base sc a)
    (h : Effect l v (stack a) (memory a) (memory s)) : TextImage riscvInstructions base s := by
  refine ⟨(p.setup.decoder.rights.entry.image s h).bytes,?_⟩
  have eq : s.mem.perm = a.mem.perm := h.access.perms
  rw [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (congrFun eq)]
  exact p.executable

#print axioms wrapper_walk
#print axioms scalar_image
#print axioms parse_image
#print axioms parse_walk
#print axioms Parsing.walk
#print axioms Program.granted
#print axioms Program.text

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
