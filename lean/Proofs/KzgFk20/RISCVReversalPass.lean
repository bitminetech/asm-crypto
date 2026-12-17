import Proofs.KzgFk20.RISCVReversalEntry
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : CPU}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.RISCV64 (Invocation codeRegion inputRegion)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)

open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)
abbrev ReversePath (w : Session) (b : Bool) (s : CPU) :=
  Crypto.Poly1305.RISCV64.Replay Crypto.KzgBitReversal.riscvInstructions w.reverseBase s
    (Crypto.KzgBitReversal.RISCV64.callCode 7 144)

theorem Ready.extended {op : Crypto.X25519.Invert.RISCV64.Op} (h : w.Ready b s)
    (g : (op.accesses s).all (Access.permitted s.mem) = true) : w.Ready b (op.step s) := by
  have perm := op.permissions s
  refine ⟨h.code.after_step (op := op) g,
    ⟨h.exec.align,(exec_of_perm perm _ _).trans h.exec.executable⟩,?_,
    fun p hp => (write_of_perm perm _ _).trans (h.write p hp)⟩
  intro p hp
  cases op with
  | core i =>
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one,Crypto.X25519.Invert.RISCV64.Op.step] using
      i.permitted_after s (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h.read p hp)
  | shiftRight => exact h.read p hp

theorem preservePoly {bytes base ops}
    (h : w.Ready b s) (path : Crypto.Poly1305.RISCV64.Replay bytes base s ops es t) :
    w.Ready b t ∧ ∀ p, (view t).perm p = (view s).perm p := by
  induction path with
  | nil => exact ⟨h,fun _ => rfl⟩
  | @step s t op ops events _ g _ ih =>
    obtain ⟨r,perm⟩ := ih (h.extended (op := .core (.core op)) g)
    exact ⟨r,fun p => (perm p).trans (op.permissions s p)⟩

structure ReversalPass (w : Session) (b : Bool) (s t : CPU) (fs : Events) : Prop where
  path : w.ReversePath b s fs t
  ret : ChildReturn s t
  frame : ReturnFrame w.req w.frame (view s) (view t) w.req.points.Contains
  rev : G1Fft.Reversed w.req.points (view s) (view t) 7

theorem IntoReversal.restore (a : w.IntoReversal b o s es e) (r : w.ReversalImage b s)
    (path : w.ReversePath b s fs t)
    (ans : Crypto.KzgBitReversal.RISCV64.NativeResult (a.invocation r) t) : w.ReversalPass b s t fs := by
  have eq := ans.entriesEq
  change Crypto.KzgBitReversal.entries (bits := 7) (stride := 144)
    (s.reg 10#5) (view t).read8 = Crypto.KzgBitReversal.reference
      (Crypto.KzgBitReversal.entries (s.reg 10#5) (view s).read8) at eq
  rw [a.arg0] at eq
  refine ⟨path,?_,⟨?_⟩,eq⟩
  · exact ⟨ans.returns,ans.saved 2#5 (by decide +kernel),ans.saved 9#5 (by decide +kernel),ans.saved 18#5 (by decide +kernel),ans.saved 19#5 (by decide +kernel),ans.saved 20#5 (by decide +kernel),ans.saved 21#5 (by decide +kernel),ans.saved 22#5 (by decide +kernel),ans.saved 23#5 (by decide +kernel)⟩
  · intro p hf hx
    rw [← a.arena_eq] at hx
    exact ans.outside p hx

theorem ReversalPass.ready (a : w.ReversalPass b s t fs) (h : w.Ready b s) :
    w.Ready b t ∧ ∀ p, (view t).perm p = (view s).perm p :=
  preservePoly h a.path

def reversalCost := 2 + Crypto.KzgBitReversal.RISCV64.stepBound 7 144

theorem reversal_pair (a : w.IntoReversal b o s es e) (g : w.IntoReversal b' u t es e)
    (r : w.ReversalImage b s) (q : w.ReversalImage b' t) :
    ∃ x y fs, w.ReversalPass b s x fs ∧ w.ReversalPass b' t y fs ∧ fs.length ≤ reversalCost := by
  have state := a.arg0.trans g.arg0.symm
  have len := a.arg1.trans g.arg1.symm
  have stride := a.arg2.trans g.arg2.symm
  have ret := a.ret.trans g.ret.symm
  obtain ⟨x,y,fs,p,j,bound,lft,rgt⟩ := Crypto.KzgBitReversal.RISCV64.paired_at
    (a.invocation r) (g.invocation q) rfl ⟨ret,state,rfl,rfl,len,stride⟩
  exact ⟨x,y,fs,a.restore r p lft,g.restore q j rgt,bound⟩

#print axioms reversal_pair
#print axioms ReversalPass.ready

end Session

end Crypto.Kzg.Fk20.RISCV64
