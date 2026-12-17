import Proofs.KzgFk20.X86LinearReturn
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

inductive LinearWalk (w : Session) (b : Bool) : Cpu → Events → Cpu → Prop where
  | empty (s) : LinearWalk w b s [] s
  | main {s es t} (path : w.Parent b s es t) : LinearWalk w b s es t
  | child {s u t es fs e} (enter : w.IntoLinear b s u es e) (pass : w.LinearPass b u t fs e) :
      LinearWalk w b s (es ++ fs) t
  | append {s u t es fs} (p : LinearWalk w b s es u) (q : LinearWalk w b u fs t) :
      LinearWalk w b s (es ++ fs) t

def roundBound (e : Nat) : Nat := G1Lincomb.X86_64.instructionBound (width e) + 29

structure Advanced (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory)
    (s t : Cpu) (es : Events) (e : Nat) : Prop where
  path : w.LinearWalk b s es t
  keep : Preserved w.req w.frame (view s) (view t)
  done : w.LinearAt b st m t e

theorem Selected.back (a : Selected rom w b st m s u es e) (pass : w.LinearPass b u t fs e) :
    w.At b t 160 (e+1) :=
  a.launch.back pass.ret (pass.ready a.launch.ready)

theorem Selected.finish (a : Selected rom w b st m s u es e) (pass : w.LinearPass b u t fs e)
    (he : e < 63) (input : w.req.Inputs st m) :
    w.Advanced b st m s (execute linearNext t) (es ++ fs ++ parentTrace linearNext t) (e+1) := by
  obtain ⟨_,building,frame⟩ := pass.advance he input a.data
  obtain ⟨path,after,mem⟩ := (a.back pass).follow_linearNext (by omega)
  have stable := (a.stable.linear pass frame).parent path (.same mem)
  refine ⟨.append (.child a.launch pass) (.main path),(a.keep.trans frame).trans (.same mem),
    ⟨?_,stable,by rw [mem];exact building⟩⟩
  have eq : (e+1+1 < 64) = (e+1 < 63) := propext (by omega)
  simp only [eq] at after
  exact after

theorem LinearAt.advance_pair (a : w.LinearAt b st m s e) (g : w.LinearAt b' st' n t e)
    (he : e < 63) (left : LinearSetup rom w b m) (right : LinearSetup rom w b' n)
    (input : w.req.Inputs st m) (other : w.req.Inputs st' n)
    (same : w.req.coefficients m = w.req.coefficients n) :
    ∃ x y es, w.Advanced b st m s x es (e+1) ∧ w.Advanced b' st' n t y es (e+1) ∧
      es.length ≤ roundBound e := by
  have l := a.select he left input
  have r := g.select he right other
  obtain ⟨events,count⟩ := (a.start he).enter_linear_pair (g.start he) he
  rw [←events] at r
  have xs := linear_public l.data.fixed r.data.fixed w.layout.valid same e
  obtain ⟨x,y,fs,p,q,bound⟩ := linear_pair l.launch r.launch left.room l.child r.child xs
  obtain ⟨trace,len⟩ := (l.back p).linearNext_pair (r.back q) (by omega)
  refine ⟨_,execute linearNext y,_,l.finish p he input,?_,?_⟩
  · rw [trace]
    exact r.finish q he other
  · rw [List.length_append,List.length_append,count,len]
    unfold roundBound
    omega

#print axioms LinearAt.advance_pair

end Session

end Crypto.Kzg.Fk20.X86_64
