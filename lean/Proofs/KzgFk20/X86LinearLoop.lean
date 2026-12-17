import Proofs.KzgFk20.X86LinearRound
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : Cpu}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

def linearBound : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, e => roundBound e + linearBound d (e+1)

theorem Advanced.compose (p : w.Advanced b st m s u es e) (q : w.Advanced b st m u t fs k) :
    w.Advanced b st m s t (es ++ fs) k :=
  ⟨p.path.append q.path,p.keep.trans q.keep,q.done⟩

theorem LinearAt.all_pair (a : w.LinearAt b st m s e) (g : w.LinearAt b' st' n t e)
    (left : LinearSetup rom w b m) (right : LinearSetup rom w b' n)
    (input : w.req.Inputs st m) (other : w.req.Inputs st' n)
    (same : w.req.coefficients m = w.req.coefficients n) (d : Nat) (total : e+d = 63) :
    ∃ x y es, w.Advanced b st m s x es 63 ∧ w.Advanced b' st' n t y es 63 ∧
      es.length ≤ linearBound d e := by
  induction d generalizing e s t with
  | zero =>
    have eq : e = 63 := by omega
    subst e
    exact ⟨s,t,[],⟨.empty s,.same rfl,a⟩,⟨.empty t,.same rfl,g⟩,Nat.le_refl 0⟩
  | succ d ih =>
    obtain ⟨_,_,_,p,q,k⟩ := a.advance_pair g (by omega) left right input other same
    obtain ⟨_,_,_,x,y,h⟩ := ih p.done q.done (by omega)
    refine ⟨_,_,_,p.compose x,q.compose y,?_⟩
    rw [List.length_append,linearBound]
    exact Nat.add_le_add k h

#print axioms LinearAt.all_pair

end Session

end Crypto.Kzg.Fk20.X86_64
