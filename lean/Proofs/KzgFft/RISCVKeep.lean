import Proofs.KzgFft.RISCVFieldPair
set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000


variable {c : Context} {s t : CPU} {es : List (List Access)}

theorem preserveRead (path : c.Path s es t) (p : Address)
    (can : s.mem.canRead p 1 = true) : t.mem.canRead p 1 = true := by
  simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
    path.keeps_access (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using can)

theorem Ready.next (h : Ready c s) (path : c.Path s es t)
    (same : Unchanged c.req c.frame (view s) (view t)) : Ready c t := by
  have perm := path.keeps_permissions
  have z := h.constants
  refine ⟨h.layout,h.product,z,h.poolAligned,h.mulAlign,(exec_of_perm perm _ _).trans h.mulExec,
    fun p hp => preserveRead path p (h.poolRead p hp),
    (same.limbs z.valid z.away z.frozen (by change 32 ≤ 40;decide)).trans h.modulusMatches,
    (same.word z.valid z.away z.frozen 32 (by change 32+8 ≤ 40;decide)).trans h.inverseMatches,
    path.keeps_code h.code,⟨h.exec.align,(exec_of_perm perm _ _).trans h.exec.executable⟩,
    fun p hp => preserveRead path p (h.read p hp),
    fun p hp => (write_of_perm perm _ _).trans (h.write p hp),?_,h.addition,h.subtraction,
    (exec_of_perm perm _ _).trans h.addExec,?_,(exec_of_perm perm _ _).trans h.subExec,?_⟩
  · intro i
    exact (same.byte h.product.valid h.product.away h.product.frozen
      (byteLength riscvInstructions + i.val) (Nat.add_lt_add_left i.isLt _)).trans (h.suffix i)
  · intro i
    exact (same.byte h.addition.valid h.addition.away h.addition.frozen
      (byteLength FrAdd.riscvInstructions + i.val) (Nat.add_lt_add_left i.isLt _)).trans (h.addSuffix i)
  · intro i
    exact (same.byte h.subtraction.valid h.subtraction.away h.subtraction.frozen
      (byteLength FrSub.riscvInstructions + i.val) (Nat.add_lt_add_left i.isLt _)).trans (h.subSuffix i)


def captured (c : Context) := Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.runCode setup c.entry

def rootData (c : Context) := values c.req.roots (view c.entry) (2^c.req.k)

structure Active (c : Context) (s : CPU) : Prop where
  ready : Ready c s
  saved : ∀ p, c.frame.savedArea.Contains p → (view s).cells p = (view (captured c)).cells p
  stable : Represents (cells c.req.roots (view s)) (rootData c)
  frame : Unchanged c.req c.frame (view c.entry) (view s)

theorem Active.step (a : Active c s) (path : c.Path s es t)
    (same : Preserved c.req c.frame (view s) (view t)) : Active c t := by
  refine ⟨a.ready.next path same.frame,fun p hp => (same.saved p hp).trans (a.saved p hp),?_,
    a.frame.trans same.frame⟩
  intro i hi
  have l := a.ready.layout
  have hit := l.valid.root (i := i) hi
  have z := l.root hi
  have keep := same.frame.limbs z.valid
    (fun p hp => l.apart p (.inl (hit p hp.2)) hp.1)
    (fun p hp h => l.valid.fixed p (hit p h) hp) (Nat.le_of_eq z.width.symm)
  exact (congrArg Crypto.P256.ModAdd.Words.value keep).trans (a.stable i hi)

theorem Active.same (a : Active c s) (path : c.Path s es t) (equal : t.mem = s.mem) :
    Active c t := a.step path (.same (by unfold view;rw [equal]))

#print axioms Active.step
end Crypto.Kzg.Fft.RISCV64
