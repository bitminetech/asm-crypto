import Proofs.KzgG1Fft.RISCVReplay
import Proofs.KzgG1Fft.RISCVMove
import Proofs.KzgG1Fft.RISCVResume
import Proofs.KzgG1Fft.Protect
import Proofs.KzgG1Fft.RISCVGrants

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

variable {s t : CPU} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

abbrev States := Bool → CPU
abbrev Events := List (List Access)

structure Session where
  req : Request
  frame : Stack
  base : Address
  entry : States
  captured : States
  layout : Layout req frame
  inputs : ∀ b, req.Inputs (view (entry b))
  space : bias frame = 0

namespace Session
variable (w : Session)

abbrev Parent (b : Bool) := Crypto.RISCV64.Linked.Replay (imagesAt w.base)

structure Ready (b : Bool) (s : CPU) : Prop where
  code : Crypto.RISCV64.Linked.Loaded (imagesAt w.base) s.mem
  exec : Crypto.Poly1305.RISCV64.CodeGrants Image.riscvInstructions w.base s
  read : ∀ p, available w.req w.frame p → s.mem.canRead p 1 = true
  write : ∀ p, w.req.writable p ∨ w.frame.area.Contains p → s.mem.canWrite p 1 = true

structure Active (b : Bool) (s : CPU) : Prop where
  ready : w.Ready b s
  intact : Intact w.req w.frame (view (w.entry b)) (view s)
  saved : ∀ p, w.frame.savedArea.Contains p → (view s).cells p = (view (w.captured b)).cells p

structure At (b : Bool) (s : CPU) (p : Boundary) : Prop where
  active : w.Active b s
  mark : Mark w.req w.frame w.base s p

structure Copying (b : Bool) (s : CPU) (c : Cursor) (i : Nat) : Prop where
  active : w.Active b s
  mark : AtWord w.req w.frame w.base s c i

variable {w} {es : Events} {b : Bool} {p : Boundary} {i : Nat}
open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)

theorem Ready.path {off : Nat} {ops : List Crypto.X25519.Invert.RISCV64.Op} (h : w.Ready b s)
    (checked : Crypto.RISCV64.Linked.checkFragment referenceImages () off ops = true)
    (site : s.pc = w.base + word off)
    (perm : Crypto.X25519.Invert.RISCV64.DataGrants ops s) :
    w.Parent b s (observations ops s) (execute ops s) :=
  Crypto.RISCV64.Linked.fragment_replay (fragment w.base off ops checked) site h.code h.exec perm

theorem Ready.keep (h : w.Ready b s) (path : w.Parent b s es t) : w.Ready b t := by
  have perm := path.keeps_permissions
  refine ⟨path.keeps_code h.code,⟨h.exec.align,(exec_of_perm perm _ _).trans h.exec.executable⟩,?_,
    fun p hp => (write_of_perm perm _ _).trans (h.write p hp)⟩
  intro p hp
  simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
    path.keeps_access (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h.read p hp)


theorem Active.step (a : w.Active b s) (ready : w.Ready b t) (h : Protected w.req w.frame (view s) (view t)) :
    w.Active b t := ⟨ready,a.intact.trans h.toIntact,fun q hq => (h.saved q hq).trans (a.saved q hq)⟩

theorem Active.same (a : w.Active b s) (path : w.Parent b s es t) (e : t.mem = s.mem) :
    w.Active b t := a.step (a.ready.keep path) (.same (by unfold view;rw [e]))

theorem local_perm (path : w.Parent b s es t) : ∀ p, (view t).perm p = (view s).perm p :=
  path.keeps_permissions

theorem At.pcEq {b' : Bool} (a : w.At b s p) (z : w.At b' t p) :
    s.pc = t.pc := a.mark.pc.trans z.mark.pc.symm

theorem At.spEq {b' : Bool} (a : w.At b s p) (z : w.At b' t p) :
    s.reg 2#5 = t.reg 2#5 := a.mark.regs.stack.trans z.mark.regs.stack.symm

#print axioms Active.same
end Session

end Crypto.Kzg.G1Fft.RISCV64
