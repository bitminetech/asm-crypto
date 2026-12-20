import Proofs.KzgVerifyBlobKzgProof.ParseResult
import Proofs.ARM64.ImportedZeroPad
import Proofs.HMACSHA256.ARM64Memory

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof

open Crypto.Baseline (Address)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

structure Annotated (l : Layout) (m n : Arm64.Memory) (amount : Address) : Prop where
  access : Retained m n
  value : n.read64 l.temp.base = amount
  outside : ∀ p, ¬l.temp.Contains p → n.cells p = m.cells p

variable {l : Layout} {v : Input} {m n : Arm64.Memory} {amount : Address} {k : Stack}

theorem annotate (w : Workspace l v) (m : Arm64.Memory) (amount : Address) :
    Annotated l m (m.write64 l.temp.base amount) amount := by
  refine ⟨Retained.store _ _ _,?_,?_⟩
  · simpa only [writeWords,Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using
      writeWords_word m l.temp.base (fun _ => amount) 1 0 (by decide) (by decide)
  · intro p outside
    exact write64_cells_outside m l.temp.base p amount
      (Nat.le_trans (by change 8 ≤ 393216;decide) (caller_outside_delta _ w.temp p outside))

theorem Annotated.step (h : Annotated l m n amount) (s : Space l v k) (w : Workspace l v) :
    Trail l v k m n ∧ Unchanged m n k.localFrame :=
  Nested.trail (d := 0) ⟨Nat.zero_le _,h.access,fun p _ outside _ => h.outside p outside⟩
    s w w.temp_in w.header_temp

theorem Annotated.poly (h : Annotated l m n amount) (w : Workspace l v)
    (poly : PolynomialAt l v m) : PolynomialAt l v n :=
  poly.keep w (fun p x => h.outside p (fun y => w.poly_temp p ⟨x,y⟩))

theorem Annotated.slot (h : Annotated l m n amount) (w : Workspace l v) (a : VerifyImpl.Slot) :
    Unchanged m n (l.worker.slot a) :=
  fun p x => h.outside p (fun y => w.worker_temp p ⟨w.worker.inside a p x,y⟩)

theorem Annotated.commitment (h : Annotated l m n amount) (w : Workspace l v)
    (x : Commitment l v m) : Commitment l v n :=
  x.same w (h.slot w .commitment)

theorem Annotated.z (h : Annotated l m n amount) (w : Workspace l v)
    (x : Z l v m) : Z l v n :=
  x.same w (h.slot w .z)

#print axioms annotate
#print axioms Annotated.step
#print axioms Annotated.poly
#print axioms Annotated.slot
#print axioms Annotated.commitment
#print axioms Annotated.z

end Crypto.Kzg.VerifyBlobKzgProof
