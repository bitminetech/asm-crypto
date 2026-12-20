import Proofs.KzgVerifyBlobKzgProof.Bounds
import Proofs.KzgVerifyBlobKzgProof.Values

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.ComputeCells (fields)

def parseCode (v : Input) : Address := BlobToPoly.status (fields v.blob)

structure ParseResult (l : Layout) (v : Input) (m : Arm64.Memory) (r : Address) : Prop where
  code : r = parseCode v
  encoded : r = 0 → PolynomialAt l v m

variable {l : Layout} {v : Input} {k : Stack} {d : Nat} {m n u : Arm64.Memory} {r : Address}

theorem parseCode_cases (v : Input) : parseCode v = 0 ∨ parseCode v = 10 := by
  unfold parseCode BlobToPoly.status
  split <;> simp

theorem ParseResult.status (h : ParseResult l v m r) : r = 0 ∨ r = 10 :=
  h.code.symm ▸ parseCode_cases v

theorem ParseResult.invalid (h : ParseResult l v n r) (t : Trail l v k m n)
    (w : Workspace l v) (c : Commitment l v n) (bad : r ≠ 0) : Answer l v k m n r := by
  obtain ⟨point,hc,_⟩ := c
  have no : parseCode v ≠ 0 := fun eq => bad (h.code.trans eq)
  rw [h.status.resolve_left bad]
  exact t.bad_blob w.room hc (parser_error no)

theorem Nested.parsed (h : Nested l k d l.poly n u)
    (s : Space l v k) (w : Workspace l v) (t : Trail l v k m n)
    (c : Commitment l v n) :
    Trail l v k m u ∧ Unchanged n u k.localFrame ∧ Commitment l v u := by
  obtain ⟨run,localFrame⟩ := h.trail s w w.poly_in w.header_poly
  exact ⟨t.trans run,localFrame,c.same w (h.slot s w .commitment
    (fun p x => w.poly_worker p ⟨x.1,w.worker.inside .commitment p x.2⟩))⟩

#print axioms parseCode_cases
#print axioms ParseResult.status
#print axioms ParseResult.invalid
#print axioms Nested.parsed

end Crypto.Kzg.VerifyBlobKzgProof
