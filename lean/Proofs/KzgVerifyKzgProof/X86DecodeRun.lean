import Proofs.KzgValidateG1.X86Serial
import Proofs.KzgVerifyKzgProof.X86ScalarSite
import Proofs.KzgVerifyKzgProof.X86ScalarPublic
import Proofs.KzgVerifyKzgProof.X86ScalarResult
import Proofs.KzgVerifyKzgProof.X86PointSite
import Proofs.KzgVerifyKzgProof.X86PointResult

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Phase}

open Wrapper (callPC returnPC delta target call callPush)


structure Decoder (l : Layout) (v : Input) (base : Address) (fast : Bool) (auth : Authority) (a : Cpu) : Prop where
  rights : Rights l v base fast  auth a
  point : ∀ {s c}, Launched l v base fast a s c → c.point → PointSite fast (target c fast base) s auth
  scalar : ∀ {s c}, Launched l v base fast a s c → c.scalar → Scalar.Site (target c fast base) s auth

theorem Launched.scalar_pair (p : Decoder l v base fast auth a) (q : Decoder l v base fast right b)
    (h : Launched l v base fast a s c) (g : Launched l v base fast b t c)
    (which : c.scalar) (same : Same a b) :
    ∃ e u z, ∃ (w : Crypto.Kzg.BlobToPoly.X86_64.Parser.Passing (target c fast base) s auth) (y : Crypto.Kzg.BlobToPoly.X86_64.Parser.Passing (target c fast base) t right),
      List.length e ≤ Crypto.Kzg.FrFromBytes.X86_64.stepBound ∧
      Crypto.Kzg.VerifyKzgProof.X86_64.Scalar.Execution w e u ∧ Crypto.Kzg.VerifyKzgProof.X86_64.Scalar.Execution y e z ∧
      Resumed l v base a u c ∧ Resumed l v base b z c := by
  let w := scalarCall p.rights.entry h which (p.scalar h which)
  let y := scalarCall q.rights.entry g which (q.scalar g which)
  have shared := h.scalar_public p.rights.entry q.rights.entry g which same w y
  obtain ⟨u,e,first⟩ := Crypto.Kzg.VerifyKzgProof.X86_64.Scalar.execute w
  obtain ⟨z,d,second⟩ := Crypto.Kzg.VerifyKzgProof.X86_64.Scalar.execute y
  have eq := Crypto.Kzg.VerifyKzgProof.X86_64.Scalar.matched shared first.trace second.trace
  subst d
  exact ⟨e,u,z,w,y,first.bounded,first,second,h.scalar_resume p.rights.entry which first,
    g.scalar_resume q.rights.entry which second⟩

theorem Launched.point_pair (p : Decoder l v base fast auth a) (q : Decoder l v base fast right b)
    (h : Launched l v base fast a s c) (g : Launched l v base fast b t c)
    (which : c.point) (same : Same a b) :
    ∃ e u z, List.length e ≤ KzgValidateG1.X86_64.instructionBound fast ∧
      LinkedReplay (KzgValidateG1.X86_64.family fast (target c fast base)) (KzgValidateG1.X86_64.authority fast (target c fast base) s auth) s e u ∧
      LinkedReplay (KzgValidateG1.X86_64.family fast (target c fast base)) (KzgValidateG1.X86_64.authority fast (target c fast base) t right) t e z ∧
      Resumed l v base a u c ∧ Resumed l v base b z c := by
  have w := h.point_resources p.rights.entry which (p.point h which)
  have y := g.point_resources q.rights.entry which (q.point g which)
  have shared := h.point_public p.rights.entry q.rights.entry g which same
  obtain ⟨e,u,z,first,second,bound,r1,r2⟩ := KzgValidateG1.X86_64.paired_serial w y shared
  exact ⟨e,u,z,bound,first,second,h.point_resume p.rights.entry which r1,
    g.point_resume q.rights.entry which r2⟩

#print axioms Launched.scalar_pair
#print axioms Launched.point_pair

end Crypto.Kzg.VerifyKzgProof.X86_64.Stages
