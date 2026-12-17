import Proofs.KzgFk20.ARMReversalEntry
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
variable {s t o u : State} {c : Pad} {i j k off : Nat}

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

open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.ARM64 (Invocation codeRegion inputRegion)

open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)

def reversalProgram (w : Session) (_ : Unit) := Crypto.KzgBitReversal.ARM64.image w.reverseBase
abbrev ReversePath (w : Session) (b : Bool) := Crypto.ARM64.Linked.LinkedExecution (reversalProgram w)

structure ReversalPass (w : Session) (b : Bool) (s t : State) (fs : Events) : Prop where
  path : w.ReversePath b s fs t
  ret : ChildReturn s t
  frame : ReturnFrame w.req w.frame (view s) (view t) w.req.points.Contains
  rev : G1Fft.Reversed w.req.points (view s) (view t) 7

theorem IntoReversal.restore (a : w.IntoReversal b o s es e) (r : w.ReversalImage b s)
    (path : w.ReversePath b s fs t)
    (ans : Crypto.KzgBitReversal.ARM64.NativeResult (a.invocation r) t) : w.ReversalPass b s t fs := by
  have eq := ans.entriesEq
  change Crypto.KzgBitReversal.entries (bits := 7) (stride := 144)
    (s.readReg64 .x0) (view t).read8 = Crypto.KzgBitReversal.reference
      (Crypto.KzgBitReversal.entries (s.readReg64 .x0) (view s).read8) at eq
  rw [a.arg0] at eq
  refine ⟨path,?_,⟨?_⟩,eq⟩
  · exact ⟨ans.returns,ans.stack,ans.live,ans.abi.regs 19#5 (by decide +kernel),ans.abi.regs 20#5 (by decide +kernel),ans.abi.regs 21#5 (by decide +kernel),ans.abi.regs 22#5 (by decide +kernel),ans.abi.regs 23#5 (by decide +kernel),ans.abi.regs 24#5 (by decide +kernel),ans.abi.regs 25#5 (by decide +kernel)⟩
  · intro p hf hx
    rw [← a.arena_eq] at hx
    exact ans.outside p hx

theorem ReversalPass.ready (a : w.ReversalPass b s t fs) (h : w.Ready b s) :
    w.Ready b t ∧ ∀ p, (view t).perm p = (view s).perm p :=
  ⟨h.transport a.path,a.path.keeps_permissions⟩

def reversalCost := Crypto.KzgBitReversal.ARM64.stepBound 7 144

theorem reversal_pair (a : w.IntoReversal b o s es e) (g : w.IntoReversal b' u t es e)
    (r : w.ReversalImage b s) (q : w.ReversalImage b' t) :
    ∃ x y fs, w.ReversalPass b s x fs ∧ w.ReversalPass b' t y fs ∧ fs.length ≤ reversalCost := by
  have state := a.arg0.trans g.arg0.symm
  have len := a.arg1.trans g.arg1.symm
  have stride := a.arg2.trans g.arg2.symm
  have stack := a.stack.trans g.stack.symm
  have ret := a.ret.trans g.ret.symm
  obtain ⟨x,y,fs,p,j,bound,lft,rgt⟩ := Crypto.KzgBitReversal.ARM64.paired_at
    (a.invocation r) (g.invocation q) rfl (imageAt := reversalProgram w) (r := ())
    rfl stack state len stride ret rfl rfl
  exact ⟨x,y,fs,a.restore r p lft,g.restore q j rgt,bound⟩

#print axioms reversal_pair
#print axioms ReversalPass.ready

end Session

end Crypto.Kzg.Fk20.ARM64
