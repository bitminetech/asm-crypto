import Proofs.KzgG1Lincomb.ARMPlatform

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Session

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.BlsG1Compress.ARM64 (Platform)

inductive Part where
  | main
  | scalar (i : Crypto.Kzg.FrCanonical.ARM64.Image)
  | add (i : Crypto.BlsG1Add.Standard.ARM64.Image)

def programs (base : Address) : Part → Arm64.Program
  | .main => wrapper base
  | .scalar i => Crypto.Kzg.FrCanonical.ARM64.imageAt (receiver base .canonical) i
  | .add i => i.program (receiver base .sum)

def Walk (base : Address) (s : State) (es : Events) (t : State) :=
  LinkedExecution (programs base) s es t ∧ Platform s t

variable {base : Address} {s t : State} {es : Events}

private theorem inject {I : Type} (f : I → Part) {img : I → Arm64.Program}
    (eq : ∀ i, img i = programs base (f i)) (path : LinkedExecution img s es t) :
    LinkedExecution (programs base) s es t := by
  induction path with
  | nil s h => exact .nil s h
  | @step s out op r events allowed running site fetched rest ih =>
    rw [eq r] at site fetched
    exact .step (routine := f r) allowed running site fetched ih

private theorem local_frame {I : Type} {img : I → Arm64.Program}
    (proof : ∀ i s op, (img i).fetch s.pc = some op → Platform s (Crypto.ChaCha20.ARM64.execute op s))
    (path : LinkedExecution img s es t) : Platform s t := by
  induction path with
  | nil => exact .refl _ _
  | @step s out op r events allowed running site fetched rest ih =>
    exact RegisterFrame.trans (proof r s op site) ih

theorem main_walk (p : LinkedExecution (imageAt base) s es t) : Walk base s es t :=
  ⟨inject (fun _ => .main) (fun _ => rfl) p,local_frame (img := imageAt base)
    (fun _ s op => parent_checked s base op) p⟩

theorem scalar_walk (p : LinkedExecution (Crypto.Kzg.FrCanonical.ARM64.imageAt (receiver base .canonical)) s es t) :
    Walk base s es t := by
  refine ⟨inject .scalar (fun _ => rfl) p,local_frame ?_ p⟩
  intro i s op
  cases i with
  | canonical => exact scalar_checked s (receiver base .canonical) op
  | multiply => exact field_checked s (Crypto.Kzg.FrCanonical.ARM64.multiplyBase (receiver base .canonical)) op

def network (w : Session) : Family w where
  path _ := Walk w.base
  embed h := main_walk h
  append p q := ⟨p.1.append q.1,RegisterFrame.trans p.2 q.2⟩
  cost := price
  enough := enough

theorem connections (w : Session) : Links (network w) := by
  refine ⟨rfl,?_,?_⟩
  · intro b i es t h
    obtain ⟨_,_,_,p,rfl,rfl⟩ := h
    exact scalar_walk (base := w.base) p.linked
  · intro b s es t h
    exact ⟨inject (base := w.base) .add (fun _ => rfl) h,Crypto.BlsG1Add.Standard.ARM64.family_platform h⟩

#print axioms connections

end Crypto.Kzg.G1Lincomb.ARM64
