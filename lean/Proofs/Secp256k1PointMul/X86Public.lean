import Proofs.Secp256k1PointMul.X86Native
import Proofs.Secp256k1PointMul.X86RoundTrace
import Proofs.Secp256k1PointMul.X86BoundaryTrace

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

theorem execute_pair_bounded {base : Val} {a b : Authority} {s t : Cpu} (c : Invocation base a s) (d : Invocation base b t)
    (p q : Point) (raw : PointAdd.X86_64.pointAt s (input s).base = residues p)
    (other : PointAdd.X86_64.pointAt t (input t).base = residues q) (same : SamePublic s t) :
    ∃ outA outB events, LinkedReplay (family base) a s events outA ∧ LinkedReplay (family base) b t events outB ∧
      Result s outA (reference (readLimbs (byteView s.mem) (exponent s).base).value p) ∧
      Result t outB (reference (readLimbs (byteView t.mem) (exponent t).base).value q) ∧
      events.length ≤ instructionBound := by
  obtain ⟨l, lt, left, lr, ll, _, lpc, lfpc, lsp, lcopy, llive⟩ := execute_native c p raw
  obtain ⟨r, rt, right, rr, rl, _, rpc, rfpc, rsp, rcopy, rlive⟩ := execute_native d q other
  obtain ⟨start, inputs⟩ := entry_public c d same
  obtain ⟨rounds, outputs⟩ := ll.public rl inputs
  have ends := finish_public outputs lpc rpc llive rlive lfpc rfpc
    (lsp.trans ((congrArg (· - 344#64) same.stack).trans rsp.symm)) lcopy rcopy lr.live rr.live
  have trace : (entryEvents s ++ lt) ++ finishEvents l = (entryEvents t ++ rt) ++ finishEvents r := by
    rw [start, rounds, ends]
  exact ⟨returned l, returned r, _, left, trace.symm ▸ right, lr, rr, native_bound ll⟩

theorem execute_pair {base : Val} {a b : Authority} {s t : Cpu} (c : Invocation base a s) (d : Invocation base b t)
    (p q : Point) (raw : PointAdd.X86_64.pointAt s (input s).base = residues p)
    (other : PointAdd.X86_64.pointAt t (input t).base = residues q) (same : SamePublic s t) :
    ∃ outA outB events, LinkedReplay (family base) a s events outA ∧ LinkedReplay (family base) b t events outB ∧
      Result s outA (reference (readLimbs (byteView s.mem) (exponent s).base).value p) ∧
      Result t outB (reference (readLimbs (byteView t.mem) (exponent t).base).value q) := by
  obtain ⟨l,r,ev,p₀,q₀,rl,rr,_⟩ := execute_pair_bounded c d p q raw other same
  exact ⟨l,r,ev,p₀,q₀,rl,rr⟩

end Crypto.Secp256k1.PointMul.X86_64
