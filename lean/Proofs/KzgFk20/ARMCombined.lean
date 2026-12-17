import Proofs.KzgComputeCells.ARMExtendRun
import Proofs.KzgFk20.ARMEnter
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : State}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.ExtendedCells.ARM64 (coeff poly output table scope fixedRegions)

open Crypto.Baseline (CallAccess AccessEvent EnvironmentAccess BorrowScope)
open Crypto.Kzg.ComputeCells.ARM64 (nested nested_holds history_keeps history_permissions history_readable)

open Crypto.BlsFp6Mul.RISCV64 (restrictPerm restricted_read restricted_write)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

open Crypto.BlsG1Compress.ARM64 (Platform platform_of_view)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

inductive Piece where
  | main
  | linear (i : G1Lincomb.ARM64.Part)
  | roots (i : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Code)
  | fft (i : G1Fft.ARM64.Part)
  | reversal
  | compress (i : Crypto.BlsG1Compress.ARM64.Image)

def programs (base : Address) : Piece → Arm64.Program
  | .main => wrapper base
  | .linear i => G1Lincomb.ARM64.programs (receiver base .linear) i
  | .roots i => Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (receiver base .roots) i
  | .fft i => G1Fft.ARM64.programs (receiver base .fft) i
  | .reversal => Crypto.KzgBitReversal.ARM64.image (receiver base .reversal)
  | .compress i => Crypto.BlsG1Compress.ARM64.imageAt (receiver base .compress) i

variable {base : Address}

private theorem inject {I : Type} (f : I → Piece) {img : I → Arm64.Program}
    (eq : ∀ i, img i = programs base (f i)) (path : LinkedExecution img s es t) :
    LinkedExecution (programs base) s es t := by
  induction path with
  | nil s h => exact .nil s h
  | @step s out op r events allowed running site fetched rest ih =>
    rw [eq r] at site fetched
    exact .step (routine := f r) allowed running site fetched ih

private theorem reverse_platform (path : w.ReversePath b s es t) : Platform s t := by
  induction path with
  | nil => exact .refl _ _
  | @step s out op r events allowed running site fetched rest ih =>
    exact RegisterFrame.trans (G1Fft.ARM64.reverse_checked s w.reverseBase op site) ih

private theorem mainPath (p : w.Parent b s es t) :
    LinkedExecution (programs w.base) s es t ∧ Platform s t :=
  ⟨inject (fun _ => .main) (fun _ => rfl) p,path_platform p⟩

private theorem last_live {I : Type} {img : I → Arm64.Program} (path : LinkedExecution img s es t) :
    t.status = .Running := by
  induction path with
  | nil _ h => exact h
  | step _ _ _ _ _ ih => exact ih

theorem Walk.combined (p : w.Walk b s es t) (live : s.status = .Running) :
    LinkedExecution (programs w.base) s es t ∧ Platform s t := by
  induction p with
  | nil => exact ⟨.nil _ live,.refl _ _⟩
  | main p => exact mainPath p
  | linear a pass =>
    obtain ⟨q,plat⟩ := mainPath a.path
    have tail := pass.path
    rw [a.pc] at tail
    exact ⟨q.append (inject .linear (fun _ => rfl) tail),RegisterFrame.trans plat pass.platform⟩
  | roots a pass =>
    obtain ⟨q,plat⟩ := mainPath a.path
    have tail := pass.path
    exact ⟨q.append (inject .roots (fun _ => rfl) tail),RegisterFrame.trans plat (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.path_preserves_platform tail)⟩
  | fft a pass =>
    obtain ⟨q,plat⟩ := mainPath a.path
    have tail := pass.path
    rw [a.pc] at tail
    exact ⟨q.append (inject .fft (fun _ => rfl) tail),RegisterFrame.trans plat pass.platform⟩
  | reversal a pass =>
    obtain ⟨q,plat⟩ := mainPath a.path
    have tail := pass.path
    exact ⟨q.append (inject (fun _ => .reversal) (fun _ => rfl) tail),RegisterFrame.trans plat (reverse_platform tail)⟩
  | compress a pass =>
    obtain ⟨q,plat⟩ := mainPath a.path
    have tail := pass.path
    exact ⟨q.append (inject .compress (fun _ => rfl) tail),RegisterFrame.trans plat pass.platform⟩

  | append _ _ a g =>
    obtain ⟨q,plat⟩ := a live
    obtain ⟨tail,after⟩ := g (last_live q)
    exact ⟨q.append tail,RegisterFrame.trans plat after⟩

#print axioms Walk.combined

end Session

end Crypto.Kzg.Fk20.ARM64
