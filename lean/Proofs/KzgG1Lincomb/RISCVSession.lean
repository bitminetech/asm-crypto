import Proofs.KzgG1Lincomb.RISCVOperations
import Proofs.KzgG1Lincomb.RISCVReplay
import Proofs.KzgG1Lincomb.Protect

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

variable {s t : CPU} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

abbrev word (n : Nat) := BitVec.ofNat 64 n
abbrev view (s : CPU) := s.mem

def Live (_ : CPU) := True
def returnSite (s : CPU) := s.reg 1#5

def site : Site → Nat
  | .canonical => 122
  | .bucket => 268
  | .running => 326
  | .sum => 368
  | .total => 416
  | .twice => 464

open Crypto.Kzg.G1Lincomb.Image
def delta (op : Site) := if op = .canonical then riscvCanonicalDelta else riscvAddDelta

def receiver (base : Address) (op : Site) := base + BitVec.ofInt 64 (delta op)
def link (base : Address) (op : Site) := base + BitVec.ofNat 64 (site op + 4)

def Params (r : Request) (f : Stack) (c : Cursor) (op : Site) (s : CPU) :=
  s.reg 10#5 = (op.first r f c).base ∧ s.reg 11#5 = op.arg1 r f c ∧
  (op ≠ .canonical → s.reg 12#5 = (op.dest r f c).base)

abbrev States := Bool → CPU
abbrev Events := List (List Access)

structure Session where
  req : Request
  frame : Stack
  base : Address
  entry : States
  captured : States
  layout : Enough req frame
  inputs : ∀ b, req.Inputs (view (entry b))

namespace Session
variable (w : Session)

abbrev Parent (b : Bool) := Crypto.RISCV64.Linked.Replay (imagesAt w.base)

def constant : Region := ⟨w.base + 5768#64,144⟩

structure Ready (b : Bool) (s : CPU) : Prop where
  code : Crypto.RISCV64.Linked.Loaded (imagesAt w.base) s.mem
  exec : Crypto.Poly1305.RISCV64.CodeGrants Image.riscvInstructions w.base s
  can : ∀ p, available w.req w.frame p ∨ w.constant.Contains p → s.mem.canRead p 1 = true
  write : ∀ p, w.req.writable p ∨ w.frame.area.Contains p → s.mem.canWrite p 1 = true

structure Active (b : Bool) (s : CPU) : Prop where
  ready : w.Ready b s
  intact : Intact w.req w.frame (view (w.entry b)) (view s)
  saved : ∀ p, w.frame.savedArea.Contains p → (view s).cells p = (view (w.captured b)).cells p

variable {w} {es : Events} {b : Bool} {i : Nat}
open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)

theorem Ready.read (h : w.Ready b s) (p : Address) (hp : available w.req w.frame p) :
    s.mem.canRead p 1 = true := h.can p (.inl hp)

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
    path.keeps_access (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h.can p hp)


theorem Active.step (a : w.Active b s) (ready : w.Ready b t) (h : Protected w.req w.frame (view s) (view t)) :
    w.Active b t := ⟨ready,a.intact.trans h.toIntact,fun q hq => (h.saved q hq).trans (a.saved q hq)⟩

theorem Active.same (a : w.Active b s) (path : w.Parent b s es t) (e : t.mem = s.mem) :
    w.Active b t := a.step (a.ready.keep path) (.same (by unfold view;rw [e]))

theorem local_perm (path : w.Parent b s es t) : ∀ p, (view t).perm p = (view s).perm p :=
  path.keeps_permissions

structure Incoming (w : Session) (b : Bool) (op : Site) (c : Cursor) (u : CPU) : Prop where
  active : w.Active b u
  valid : c.Valid w.req.n op
  site : u.pc = receiver w.base op
  stack : u.reg 2#5 = w.frame.low
  linkReg : returnSite u = link w.base op
  live : True
  params : Params w.req w.frame c op u
  input : ChildInputs w.req w.frame c (view u) op

structure Kept (s t : CPU) : Prop where
  live : True
  pc : t.pc = returnSite s
  stack : t.reg 2#5 = s.reg 2#5
  vals : t.reg 9#5 = s.reg 9#5
  count : t.reg 18#5 = s.reg 18#5
  roots : t.reg 19#5 = s.reg 19#5
  frame : t.reg 20#5 = s.reg 20#5
  depth : t.reg 21#5 = s.reg 21#5
  stride : t.reg 22#5 = s.reg 22#5
  index : t.reg 23#5 = s.reg 23#5
  low : t.reg 24#5 = s.reg 24#5
  high : t.reg 25#5 = s.reg 25#5

structure Family (w : Session) where
  path : Bool → CPU → Events → CPU → Prop
  embed : ∀ {b s es t}, w.Parent b s es t → path b s es t
  append : ∀ {b s es t fs u}, path b s es t → path b t fs u → path b s (es ++ fs) u
  cost : Nat
  enough : 100 ≤ cost

namespace Family

variable {a : Family w} {op : Site} {u : CPU} {c : Cursor}

structure Child (a : Family w) (b : Bool) (op : Site) (c : Cursor) (u : CPU) (es : Events) (t : CPU) : Prop where
  run : a.path b u es t
  ready : w.Ready b t
  kept : Kept u t
  perm : ∀ p, (view t).perm p = (view u).perm p
  frame : Frame w.frame (op.dest w.req w.frame c) (view u) (view t)
  result : ChildResult w.req w.frame c (view u) (view t) op

structure Callees (a : Family w) : Prop where
  invoke : ∀ {c : Cursor} {U : States} (op : Site), (∀ b, w.Incoming b op c (U b)) →
    ∃ (es : Events) (T : States), 7 + es.length ≤ a.cost ∧ ∀ b, Child a b op c (U b) es (T b)

end Family
end Session
end Crypto.Kzg.G1Lincomb.RISCV64
